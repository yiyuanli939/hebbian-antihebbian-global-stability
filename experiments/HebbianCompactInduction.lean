import HebbianIteratedFreezing
import HebbianSpectralLadder
import HebbianOrbitFloors

/-!
# Finite spectral induction with regenerated floors

Every raised covariance with a positive lowest sector is SPD and has a
finite spectral upper bound. The compact extrema theorem therefore supplies
both required lower matrix bounds directly at every induction step.
-/

namespace HebbianCompactInduction

open Matrix Filter Set HebbianIteratedFreezing
open scoped Topology

variable {X : Type*} [MetricSpace X] {k n : ℕ}

private theorem sector_posDef {A : Input n} (S : Sector A) : A.PosDef := by
  have h : (S.μ • (1 : Input n)).PosDef := Matrix.PosDef.one.smul S.positive
  have hh := h.add_posSemidef S.lower
  convert hh using 1
  abel

private theorem scalar_upper {A : Input n} (hn : 0 < n) (hA : A.PosDef) :
    ∃ H : ℝ, 0 ≤ H ∧ (H • 1 - A).PosSemidef := by
  obtain ⟨_,H,_,hb,_,z,_,v,hv,he⟩ :=
    HebbianCompactRayleigh.compact_extrema (X := Unit) (K := univ)
      (M := fun _ => A) hn isCompact_univ univ_nonempty continuousOn_const (fun _ _ => hA)
  have hq := hA.posSemidef.dotProduct_mulVec_nonneg v
  change A *ᵥ v = H • v at he
  refine ⟨H,?_,(hb () (mem_univ ())).2⟩
  simpa only [star_trivial, he, dotProduct_smul,smul_eq_mul,hv,mul_one] using hq

/-- This theorem produces the HasFloors interface at every iteration,
including for the transformed input rather than just the original system. -/
theorem omega_floors (φ : Flow ℝ X) (x₀ : X) {C : Set X} (hc : IsCompact C)
    (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) :
    HasFloors φ (omegaLimit atTop φ {x₀}) τ k n := by
  intro A S W M hw hm sol x hx
  have ha := sector_posDef S
  obtain ⟨H,hH,hhi⟩ := scalar_upper hn ha
  have boxes := HebbianOrbitFloors.compact_invariant_orbit_boxes φ
    (HebbianOmegaChains.compact_limit φ x₀ hc htail) hk ⟨x,hx⟩
    (fun y hy s => (HebbianOmegaChains.limitFlow φ x₀ s ⟨y,hy⟩).property)
    W M hw.continuousOn hm.continuousOn hτ hhalf S.positive.le hH ha S.lower hhi sol x hx
  exact ⟨boxes.1, boxes.2.2.1⟩

/-- Every point of the compact interior omega-limit is an actual equilibrium.
The only input-specific combinatorial datum is a finite projector ladder. -/
theorem equilibria_on_omega (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {A : Input n} (ladder : Ladder n A)
    (W : X → Feed k n) (M : X → Input k) (hW : Continuous W) (hM : Continuous M)
    (sol : SolOn φ (omegaLimit atTop φ {x₀}) τ A W M) :
    ∀ x ∈ omegaLimit atTop φ {x₀}, (M x).PosDef ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A (W x) (M x) = 0 ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A (W x) (M x) = 0 := by
  have fixed := constant_along_limit φ x₀ hc htail hτ.ne' ladder
    (omega_floors φ x₀ hc htail hk hn hτ hhalf) W M hW hM sol
  exact fun x hx => stationary_of_frozen φ _ A W M sol hx (fixed x hx)

/-- The compact interior omega-limit theorem with neither projector-ladder
data nor spectral boxes as hypotheses. Internal input multiplicities and an
absent eigengap are allowed for this equilibrium-set conclusion. -/
theorem equilibria_on_omega_of_posDef (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {A : Input n} (hA : A.PosDef)
    (W : X → Feed k n) (M : X → Input k) (hW : Continuous W) (hM : Continuous M)
    (sol : SolOn φ (omegaLimit atTop φ {x₀}) τ A W M) :
    ∀ x ∈ omegaLimit atTop φ {x₀}, (M x).PosDef ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A (W x) (M x) = 0 ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A (W x) (M x) = 0 := by
  obtain ⟨ladder⟩ := HebbianSpectralLadder.exists_ladder hn hA
  exact equilibria_on_omega φ x₀ hc htail hk hn hτ hhalf ladder W M hW hM sol

end HebbianCompactInduction
