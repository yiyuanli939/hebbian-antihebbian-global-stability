import HebbianConditionalInjectivity

namespace HebbianConditionalHeld

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State field)
open HebbianEndpointSecant (Mat)

variable {k n : ℕ} {τ : ℝ} {A : Mat n n}

/-- On every finite closed time window, holding the initial feedback coordinates
fixed and projecting the true flow to its final rectangular coordinate is injective. -/
theorem held_injective (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {T : ℝ} (hT : 0 ≤ T) {K : Set (State k n)} {φ : State k n → ℝ → State k n}
    (hinit : ∀ x ∈ K, φ x 0=x)
    (hpos : ∀ x ∈ K, ∀ t ∈ Icc 0 T, (symOf (φ x t).2).PosDef)
    (hderiv : ∀ x ∈ K, ∀ t ∈ Icc 0 T, HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) :
    InjOn (fun x => ((φ x T).1,x.2)) K :=
  HebbianConditionalInjectivity.retained_injective hτ hhalf hA hT φ hinit
    (fun x hx t ht => ⟨hpos x hx t ht, hderiv x hx t ht⟩)

#print axioms held_injective

end HebbianConditionalHeld
