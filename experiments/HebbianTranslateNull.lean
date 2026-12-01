import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Normed.Module.Basic

/-! A one-direction criterion for an outer-null trapped set. Neither a spectral
splitting nor measurability of the original trapped set is required. -/
namespace HebbianTranslateNull

open Set MeasureTheory Function
open scoped Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Disjoint translates all have the same Haar measure. In an s-finite space at
most countably many disjoint measurable sets can have positive measure. -/
theorem null_of_disjoint_translates (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    {S : Set E} (hs : MeasurableSet S) (v : E)
    (hline : ∀ (t u : ℝ) (x : E), t • v+x ∈ S → u • v+x ∈ S → t = u) : μ S = 0 := by
  let P (t : ℝ) : Set E := (fun x => t • v + x) ⁻¹' S
  have hm (t : ℝ) : MeasurableSet (P t) := hs.preimage (continuous_const.add continuous_id).measurable
  have hd : Pairwise (Disjoint on P) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    exact fun x ht hu => htu (hline t u x ht hu)
  have hh := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=μ) hm hd
  by_contra h
  apply Set.not_countable_univ (α:=ℝ)
  apply hh.mono
  intro t _
  change 0 < μ ((fun x => t • v + x) ⁻¹' S)
  rw [measure_preimage_add]
  exact pos_iff_ne_zero.mpr h

/-- Strict positivity along a single line excludes all nonzero differences in
that direction. Passing to the closure supplies a measurable superset even
when the trapped initial states were defined by quantifying over solutions. -/
theorem null_of_pairwise_nonpos (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    {S : Set E} (q : E → ℝ) (hq : Continuous q) (v : E)
    (hpos : ∀ t : ℝ, t ≠ 0 → 0 < q (t • v))
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, q (x-y) ≤ 0) : μ S = 0 := by
  let D : Set (E × E) := {p | q (p.1-p.2) ≤ 0}
  have hD : IsClosed D := isClosed_le (hq.comp (continuous_fst.sub continuous_snd)) continuous_const
  have hs : S ×ˢ S ⊆ D := fun p hp => hdiff p.1 hp.1 p.2 hp.2
  have hh := closure_minimal hs hD
  rw [closure_prod_eq] at hh
  apply measure_mono_null subset_closure
  apply null_of_disjoint_translates μ isClosed_closure.measurableSet v
  intro t u x ht hu
  by_contra h
  have hn : q ((t • v+x)-(u • v+x)) ≤ 0 := hh (Set.mk_mem_prod ht hu)
  rw [add_sub_add_right_eq_sub,← sub_smul] at hn
  exact (not_lt_of_ge hn) (hpos _ (sub_ne_zero.mpr h))

end HebbianTranslateNull
