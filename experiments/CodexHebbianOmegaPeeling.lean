import CodexHebbianOmegaChains
import CodexHebbianChainLyapunov
import HebbianStationaryRank

/-!
# A spectral response sector on a precompact orbit

When stationarity pins the Gram operator on the image of the response,
one finite set of critical values controls the energy on the whole
omega-limit. No prior selection of a common output frame is needed.
-/

namespace HebbianOmegaPeeling

open Set Filter Matrix HebbianOmegaChains HebbianChainLyapunov
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- On the omega-limit, the response energy is constant, its orbit derivative
vanishes, and its Gram operator acts as the squared eigenvalue on its image. -/
theorem sector_on_omega {k n : ℕ} (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    (B : X → Matrix (Fin k) (Fin n) ℝ) (g : X → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hV : ContinuousOn (fun x => (B x * (B x)ᵀ).trace) (omegaLimit atTop φ {x₀}))
    (hm : ∀ x ∈ omegaLimit atTop φ {x₀},
      AntitoneOn (fun t => (B (φ t x) * (B (φ t x))ᵀ).trace) (Ici 0))
    (hd : ∀ x ∈ omegaLimit atTop φ {x₀},
      HasDerivWithinAt (fun t => (B (φ t x) * (B (φ t x))ᵀ).trace) (g x) (Ici 0) 0)
    (hpin : ∀ x ∈ omegaLimit atTop φ {x₀}, g x = 0 →
      ∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ ^ 2 • (B x *ᵥ v)) :
    (∀ x ∈ omegaLimit atTop φ {x₀}, ∀ y ∈ omegaLimit atTop φ {x₀},
      (B x * (B x)ᵀ).trace = (B y * (B y)ᵀ).trace) ∧
    (∀ x ∈ omegaLimit atTop φ {x₀}, g x = 0 ∧
      ∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ ^ 2 • (B x *ᵥ v)) := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (compact_limit φ x₀ hc htail)
  let ψ := limitFlow φ x₀
  let V (p : K) := (B p.val * (B p.val)ᵀ).trace
  obtain ⟨T,hT⟩ := HebbianStationaryRank.finite_pinned_values k n hμ
  have hconst : ∀ p q : K, V p = V q :=
    constant_of_finite_zero_derivative_values (φ := ψ.toFun) (g := fun p => g p.val)
      (fun p => ψ.map_zero_apply p) (ψ.continuous_toFun 1)
      (continuousOn_iff_continuous_domRestrict.mp hV) T.finite_toSet (fun p => hm p p.property)
      (fun p => hd p p.property)
      (fun p hg => hT (B p.val) (hpin p.val p.property hg))
      (omega_hasUnitChains φ x₀ hc htail)
  refine ⟨fun x hx y hy => hconst ⟨x,hx⟩ ⟨y,hy⟩, ?_⟩
  intro x hx
  let p : K := ⟨x,hx⟩
  have hstat : g x = 0 :=
    stationary_of_equal_endpoints (hm x hx)
      (hconst (ψ 1 p) (ψ 0 p)) (hd x hx)
  exact ⟨hstat, hpin x hx hstat⟩

end HebbianOmegaPeeling
