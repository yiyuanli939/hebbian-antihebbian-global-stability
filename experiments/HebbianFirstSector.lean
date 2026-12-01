import CodexHebbianOmegaPeeling
import HebbianSectorResponse

/-!
# The first spectral sector on an interior limit set

The hypotheses encode a continuous ambient flow and the two uniform spectral
floors on its omega-limit. Only on that limit set must the observables solve
the official ODE. Taking a predecessor by one time unit gives two-sided
contact at positive physical time, even at the initial point of each orbit.
-/

namespace HebbianFirstSector

open Set Filter Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianOmegaChains HebbianSectorResponse
open scoped Topology

variable {X : Type*} [MetricSpace X] {k n : ℕ}

/-- Dissipation of the squared response to one whole input eigenspace. -/
noncomputable def diss (μ : ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  ∑ j, -4 * (B.col j ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ B.col j))

/-- If the response is pinned for every forward time, its weight block is
fixed, including the angular coordinates invisible to its squared norm. -/
theorem frozen_block {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (P : Matrix (Fin n) (Fin n) ℝ)
    (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hpin : ∀ s, 0 ≤ s → Matrix.of (M s) * (Matrix.of (W s) * P) =
      μ • (Matrix.of (W s) * P)) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.of (W t) * P = Matrix.of (W 0) * P := by
  ext i j
  let a := fun s => (Matrix.of (W s) *ᵥ P.col j) i
  have ha (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt a 0 (Ici 0) s := by
    let B := Matrix.of (W s) * P
    let N := Matrix.of (M s)
    have hid := (Matrix.isUnit_iff_isUnit_det N).mp (sol s hs).1.isUnit
    have herr : (1 - μ • N⁻¹) * B = 0 := by
      have hNB : N * B = μ • B := hpin s hs
      have h := congrArg (fun H : Matrix (Fin k) (Fin n) ℝ => N⁻¹ * H) hNB
      change N⁻¹ * (N * B) = N⁻¹ * (μ • B) at h
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul N hid, Matrix.one_mul, Matrix.mul_smul] at h
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← h, sub_self]
    have hv : (1 - μ • N⁻¹) *ᵥ (Matrix.of (W s) *ᵥ P.col j) = 0 := by
      rw [← Matrix.mulVec_single_one P j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, show (1-μ • N⁻¹) * (Matrix.of (W s) * P) = 0 from herr, Matrix.zero_mulVec]
    have hd := HebbianSpectralPeeling.response_deriv sol (he j) hs i
    change HasDerivWithinAt a (((-2:ℝ) • ((1-μ • N⁻¹) *ᵥ (Matrix.of (W s) *ᵥ P.col j))) i)
      (Ici 0) s at hd
    simpa only [hv, smul_zero, Pi.zero_apply] using hd
  have hh := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (C := 0) ha (by simp) (by exact le_refl (0:ℝ)) ht
  have heq' : a t = a 0 := by simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hh
  exact heq'

theorem first_sector (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    {τ μ : ℝ} (hτ : τ ≠ 0) (hμ : 0 < μ)
    (A P : Matrix (Fin n) (Fin n) ℝ) (hA : (A - μ • 1).PosSemidef)
    (hs : Pᵀ = P) (hi : P * P = P) (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hfix : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u)
    (W : X → Matrix (Fin k) (Fin n) ℝ) (M : X → Matrix (Fin k) (Fin k) ℝ)
    (hW : Continuous W)
    (hsol : ∀ x ∈ omegaLimit atTop φ {x₀}, IsSolution τ A
      (fun t => Matrix.of.symm (W (φ t x))) (fun t => Matrix.of.symm (M (φ t x))))
    (hf : ∀ x ∈ omegaLimit atTop φ {x₀}, (M x - μ • 1).PosSemidef)
    (hG : ∀ x ∈ omegaLimit atTop φ {x₀}, (W x * (W x)ᵀ - μ^2 • 1).PosSemidef) :
    let B := fun x => W x * P
    (∀ x ∈ omegaLimit atTop φ {x₀}, ∀ y ∈ omegaLimit atTop φ {x₀},
       (B x * (B x)ᵀ).trace = (B y * (B y)ᵀ).trace) ∧
    (∀ x ∈ omegaLimit atTop φ {x₀},
       diss μ (M x) (B x) = 0 ∧ M x * B x = μ • B x ∧
       (∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ^2 • (B x *ᵥ v)) ∧
       ∀ t : ℝ, 0 ≤ t → B (φ t x) = B x) := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  let B := fun x => W x * P
  let V := fun x => (B x * (B x)ᵀ).trace
  let g := fun x => diss μ (M x) (B x)
  have hinv (t : ℝ) {x : X} (hx : x ∈ K) : φ t x ∈ K :=
    ((limitFlow φ x₀) t ⟨x,hx⟩).property
  have hV : Continuous V := by dsimp [V,B]; fun_prop
  have hpin (x : X) (hx : x ∈ K) (hg : g x = 0) :
      ∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ^2 • (B x *ᵥ v) := by
    let y := φ (-1) x
    have hy : y ∈ K := hinv _ hx
    have horb : φ 1 y = x := by dsimp [y]; rw [← φ.map_add]; norm_num
    have hder := sector_energy_deriv (hsol y hy) P he (t := 1) zero_le_one
    have hh : deriv (fun s => V (φ s y)) 1 = 0 := by
      have heq : deriv (fun s => V (φ s y)) 1 = g (φ 1 y) :=
        (hder.hasDerivAt (Ici_mem_nhds zero_lt_one)).deriv
      rw [heq,horb,hg]
    have hGr : (W (φ 1 y) * (W (φ 1 y))ᵀ - μ^2 • 1).PosSemidef :=
      hG _ (hinv _ hy)
    have hh' := (solution_stationary_sector_rank (hsol y hy) hτ hμ hA P hs hi he hfix
      (fun s _ => hf _ (hinv s hy)) zero_lt_one hGr hh).1
    change ∀ v, (B (φ 1 y) * (B (φ 1 y))ᵀ) *ᵥ (B (φ 1 y) *ᵥ v) =
      μ^2 • (B (φ 1 y) *ᵥ v) at hh'
    rwa [horb] at hh'
  have result := HebbianOmegaPeeling.sector_on_omega φ x₀ hc htail B g hμ hV.continuousOn
    (fun x hx => sector_energy_antitone (hsol x hx) P he (fun s _ => hf _ (hinv s hx))) (fun x hx => by
      have hd := sector_energy_deriv (hsol x hx) P he (t := 0) le_rfl
      change HasDerivWithinAt (fun u => V (φ u x)) (g (φ 0 x)) (Ici 0) 0 at hd
      rwa [φ.map_zero_apply] at hd) hpin
  have hMB (x : X) (hx : x ∈ K) : M x * B x = μ • B x := by
    have hpd := (hsol x hx 0 le_rfl).1
    change (M (φ 0 x)).PosDef at hpd
    rw [φ.map_zero_apply] at hpd
    exact sector_equality (B x) hpd (hf x hx) (result.2 x hx).1
  refine ⟨result.1, fun x hx => ⟨(result.2 x hx).1, hMB x hx, (result.2 x hx).2, ?_⟩⟩
  intro t ht
  have h := frozen_block (hsol x hx) P he (fun s _ => hMB _ (hinv s hx)) ht
  change B (φ t x) = B (φ 0 x) at h
  rwa [φ.map_zero_apply] at h

end HebbianFirstSector
