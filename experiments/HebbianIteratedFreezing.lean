import HebbianFirstSector
import HebbianShiftedSolution

/-!
# Finite induction through the distinct input eigenvalues

The remaining geometric inputs are an explicit finite ladder of spectral
projectors and the compact spectral-box estimate for solution observables.
Each change of the observables is constructed here, and the official ODE
for the new observables is proved from the old one.
-/

namespace HebbianIteratedFreezing

open Set Matrix Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianFirstSector HebbianShiftedSolution HebbianRaiseSector
open scoped Topology

variable {X : Type*} [MetricSpace X] {k n : ℕ}

abbrev Input (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Feed (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ

/-- Data of the complete lowest input eigenspace. -/
structure Sector (A : Input n) where
  μ : ℝ
  positive : 0 < μ
  lower : (A - μ • 1).PosSemidef
  P : Input n
  symm : Pᵀ = P
  idem : P * P = P
  eigen : ∀ j, A *ᵥ P.col j = μ • P.col j
  fixes : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u

/-- The recursive constructor changes the actual input to A+δP. The last
projector equals the identity. No orbit or flow occurs in this data. -/
inductive Ladder (n : ℕ) : Input n → Type where
  | terminal {A} (S : Sector A) (hP : S.P = 1) : Ladder n A
  | raise {A} (S : Sector A) (δ : ℝ) (hδ : 0 < δ)
      (rest : Ladder n (A + δ • S.P)) : Ladder n A

/-- Official ODE on the complete base orbits in K, evaluated forward
in physical time from each possible point in K. -/
def SolOn (φ : Flow ℝ X) (K : Set X) (τ : ℝ) (A : Input n)
    (W : X → Feed k n) (M : X → Input k) : Prop :=
  ∀ x ∈ K, IsSolution τ A (fun t => Matrix.of.symm (W (φ t x)))
    (fun t => Matrix.of.symm (M (φ t x)))

/-- Ambient compact spectral-box input, reusable at each higher spectral
level. It has no freezing, rank quantization or monotonicity hypothesis. -/
def HasFloors (φ : Flow ℝ X) (K : Set X) (τ : ℝ) (k n : ℕ) : Prop :=
  ∀ (A : Input n) (S : Sector A) (W : X → Feed k n) (M : X → Input k),
    Continuous W → Continuous M → SolOn φ K τ A W M →
      ∀ x ∈ K, (M x - S.μ • 1).PosSemidef ∧
        (W x * (W x)ᵀ - S.μ^2 • 1).PosSemidef

private theorem feedback_at_terminal (W : Feed k n) (M : Input k) {μ : ℝ}
    (hμ : 0 < μ) (hp : M * W = μ • W)
    (hG : (W * Wᵀ - μ^2 • 1).PosSemidef) : M = μ • 1 := by
  let G := W * Wᵀ
  have hpos : (μ^2 • (1 : Input k)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hg : G.PosDef := by
    have hh := hpos.add_posSemidef hG
    convert hh using 1
    dsimp [G]
    abel
  have hinv := G.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det G).mp hg.isUnit)
  have hg' : M * G = (μ • (1 : Input k)) * G := by
    change M * (W * Wᵀ) = (μ • (1 : Input k)) * (W * Wᵀ)
    rw [← Matrix.mul_assoc M, hp, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  have he := congrArg (fun N : Input k => N * G⁻¹) hg'
  change M * G * G⁻¹ = (μ • (1 : Input k)) * G * G⁻¹ at he
  simpa only [Matrix.mul_assoc, hinv, Matrix.mul_one] using he

/-- Conditional only on the spectral data and the compact floor theorem:
on every orbit of the limit set, both original observables are fixed for
all real times. The induction applies first_sector to each raised ODE. -/
theorem constant_along_limit (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    {τ : ℝ} (hτ : τ ≠ 0) {A : Input n} (ladder : Ladder n A)
    (box : HasFloors φ (omegaLimit atTop φ {x₀}) τ k n)
    (W : X → Feed k n) (M : X → Input k) (hW : Continuous W) (hM : Continuous M)
    (sol : SolOn φ (omegaLimit atTop φ {x₀}) τ A W M) :
    ∀ x ∈ omegaLimit atTop φ {x₀}, ∀ t : ℝ, W (φ t x) = W x ∧ M (φ t x) = M x := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  have hinv (t : ℝ) {x : X} (hx : x ∈ K) : φ t x ∈ K :=
    (HebbianOmegaChains.limitFlow φ x₀ t ⟨x,hx⟩).property
  have freeze {A : Input n} (S : Sector A) (W : X → Feed k n) (M : X → Input k)
      (hw : Continuous W) (hm : Continuous M) (hsol : SolOn φ K τ A W M)
      (x : X) (hx : x ∈ K) :
      let B := W x * S.P
      M x * B = S.μ • B ∧ (B * Bᵀ) * B = S.μ^2 • B ∧
        ∀ t : ℝ, W (φ t x) * S.P = B := by
    have floors := box A S W M hw hm hsol
    have h := (first_sector φ x₀ hc htail hτ S.positive A S.P S.lower S.symm S.idem S.eigen
      S.fixes W M hw hsol (fun z hz => (floors z hz).1) (fun z hz => (floors z hz).2)).2
    refine ⟨(h x hx).2.1,
      HebbianStationaryRank.cubic_of_image_pinning _ _ (h x hx).2.2.1, fun t => ?_⟩
    rcases le_total 0 t with ht|ht
    · exact (h x hx).2.2.2 t ht
    · have hr := (h (φ t x) (hinv t hx)).2.2.2 (-t) (by linarith)
      simpa only [← φ.map_add, neg_add_cancel, φ.map_zero_apply] using hr.symm
  induction ladder generalizing W M with
  | terminal S hP =>
    have floor := box _ S W M hW hM sol
    have fb (z : X) (hz : z ∈ K) : M z = S.μ • 1 := by
      have hpin := (freeze S W M hW hM sol z hz).1
      rw [hP, Matrix.mul_one] at hpin
      exact feedback_at_terminal _ _ S.positive hpin (floor z hz).2
    intro x hx t
    have hf := (freeze S W M hW hM sol x hx).2.2 t
    exact ⟨by simpa only [hP, Matrix.mul_one] using hf, (fb _ (hinv t hx)).trans (fb x hx).symm⟩
  | @raise A S δ hδ rest ih =>
    let B (x : X) := W x * S.P
    let V (x : X) := W x + (δ/S.μ) • B x
    let N (x : X) := M x + δ • outputProjection S.μ (B x)
    have hv : Continuous V := by dsimp [V,B]; fun_prop
    have hn : Continuous N := by dsimp [N,B,outputProjection]; fun_prop
    have f := freeze S W M hW hM sol
    have sols : SolOn φ K τ (A + δ • S.P) V N := by
      intro x hx
      have hB (t : ℝ) : W (φ t x) * S.P = B x := (f x hx).2.2 t
      have hMB (t : ℝ) (_ : 0 ≤ t) : M (φ t x) * B x = S.μ • B x := by
        have hp := (f _ (hinv t hx)).1
        simpa only [hB] using hp
      have floors := box A S W M hW hM sol
      have hp := input_support_of_floor (sol x hx) (B x) hτ S.positive S.lower S.fixes
        (fun t _ => (floors _ (hinv t hx)).1) (fun t _ => (floors _ (hinv t hx)).2) hMB
      have raised := raised_solution (sol x hx) (B x) S.positive hδ.le S.symm S.idem
        (fun t _ => hB t) hMB hp (f x hx).2.1
      simpa only [V,N,B,hB] using raised
    have stop := ih V N hv hn sols
    intro x hx t
    have eq := stop x hx t
    have same : B (φ t x) = B x := (f x hx).2.2 t
    exact ⟨by simpa only [V,same,add_left_inj] using eq.1,
      by simpa only [N,same,add_left_inj] using eq.2⟩

/-- A frozen orbit of the official ODE has both vector-field components zero.
Together with constant_along_limit this yields actual equilibria at the
points of the limit set, including the derivative conditions in the target. -/
theorem stationary_of_frozen (φ : Flow ℝ X) (K : Set X)
    {τ : ℝ} (A : Input n) (W : X → Feed k n) (M : X → Input k)
    (hsol : SolOn φ K τ A W M) {x : X} (hx : x ∈ K)
    (hf : ∀ t : ℝ, W (φ t x) = W x ∧ M (φ t x) = M x) :
    (M x).PosDef ∧ rhsW A (W x) (M x) = 0 ∧ rhsM τ A (W x) (M x) = 0 := by
  have sw : (fun t : ℝ => Matrix.of.symm (W (φ t x))) = fun _ => Matrix.of.symm (W x) :=
    funext fun t => congrArg Matrix.of.symm (hf t).1
  have sm : (fun t : ℝ => Matrix.of.symm (M (φ t x))) = fun _ => Matrix.of.symm (M x) :=
    funext fun t => congrArg Matrix.of.symm (hf t).2
  have sol := hsol x hx
  rw [sw,sm] at sol
  obtain ⟨hp,hw,hm⟩ := sol 1 zero_le_one
  have dw := (hw.hasDerivAt (Ici_mem_nhds zero_lt_one)).unique
    (hasDerivAt_const (1:ℝ) (Matrix.of.symm (W x)))
  have dm := (hm.hasDerivAt (Ici_mem_nhds zero_lt_one)).unique
    (hasDerivAt_const (1:ℝ) (Matrix.of.symm (M x)))
  exact ⟨hp,dw,dm⟩

end HebbianIteratedFreezing
