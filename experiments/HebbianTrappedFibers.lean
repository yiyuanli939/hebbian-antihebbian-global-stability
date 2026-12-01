import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith

open Set MeasureTheory Function Filter
open scoped Topology NNReal

namespace HebbianTrappedFibers

variable {C U : Type*} [NormedAddCommGroup C] [NormedAddCommGroup U]

/-- Points whose nonnegative integer iterates stay in the prescribed neighborhood. -/
def trapped (f : C × U → C × U) (s : Set (C × U)) : Set (C × U) :=
  ⋂ n : ℕ, f^[n] ⁻¹' s

/-- In a bounded trapping neighborhood the unstable-coordinate fibers are subsingletons. -/
theorem trapped_section_subsingleton {f : C × U → C × U} {s : Set (C × U)}
    {b R : ℝ} (hb : 1 < b)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x.2 - y.2‖ ≤ R)
    (hstep : ∀ x ∈ s, ∀ y ∈ s, ‖x.1 - y.1‖ ≤ ‖x.2 - y.2‖ →
      ‖(f x).1 - (f y).1‖ ≤ ‖(f x).2 - (f y).2‖ ∧
      b * ‖x.2 - y.2‖ ≤ ‖(f x).2 - (f y).2‖) (p : C) :
    (Prod.mk p ⁻¹' trapped f s).Subsingleton := by
  intro u hu v hv
  have hx := mem_iInter.mp (show (p,u) ∈ trapped f s from hu)
  have hy := mem_iInter.mp (show (p,v) ∈ trapped f s from hv)
  let x := fun n : ℕ => f^[n] (p,u)
  let y := fun n : ℕ => f^[n] (p,v)
  have hp (n : ℕ) : ‖(x n).1 - (y n).1‖ ≤ ‖(x n).2 - (y n).2‖ ∧
      b ^ n * ‖u - v‖ ≤ ‖(x n).2 - (y n).2‖ := by
    induction n with
    | zero => simp [x,y]
    | succ n ih =>
      have h := hstep (x n) (hx n) (y n) (hy n) ih.1
      simp only [x, y, iterate_succ_apply']
      refine ⟨h.1, ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.2 (by linarith)).trans h.2
  by_contra hne
  have hpos : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ‖u-v‖) hb
  exact (not_lt_of_ge ((hp n).2.trans (hdiam (x n) (hx n) (y n) (hy n))))
    ((div_lt_iff₀ hpos).mp hn)

/-- Fubini's theorem converts the expanding-fiber estimate into local nullity. -/
theorem trapped_null [MeasurableSpace C] [MeasurableSpace U]
    (μ : Measure C) (ν : Measure U) [NullSingletonClass ν]
    {f : C × U → C × U} {s : Set (C × U)} (hf : Measurable f)
    (hs : MeasurableSet s) {b R : ℝ} (hb : 1 < b)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x.2 - y.2‖ ≤ R)
    (hstep : ∀ x ∈ s, ∀ y ∈ s, ‖x.1 - y.1‖ ≤ ‖x.2 - y.2‖ →
      ‖(f x).1 - (f y).1‖ ≤ ‖(f x).2 - (f y).2‖ ∧
      b * ‖x.2 - y.2‖ ≤ ‖(f x).2 - (f y).2‖) :
    μ.prod ν (trapped f s) = 0 := by
  apply Measure.measure_prod_null_of_ae_null
    (MeasurableSet.iInter fun n : ℕ => (hf.iterate n) hs)
  exact Eventually.of_forall fun p =>
    (trapped_section_subsingleton hb hdiam hstep p).measure_zero ν

variable [NormedSpace ℝ C] [NormedSpace ℝ U]

/-- A two-point linear approximation yields the invariant expanding cone.
The product carries its maximum norm. -/
theorem cone_step_of_approx {f : C × U → C × U} {L : (C × U) →L[ℝ] (C × U)}
    {s : Set (C × U)} {ε : ℝ≥0} (hf : ApproximatesLinearOn f L s ε)
    {a b : ℝ} (hgap : a + 2 * ε ≤ b)
    (hlin : ∀ z : C × U, ‖z.1‖ ≤ ‖z.2‖ →
      ‖(L z).1‖ ≤ a * ‖z.2‖ ∧ b * ‖z.2‖ ≤ ‖(L z).2‖)
    (x : C × U) (hx : x ∈ s) (y : C × U) (hy : y ∈ s)
    (hc : ‖x.1 - y.1‖ ≤ ‖x.2 - y.2‖) :
    ‖(f x).1 - (f y).1‖ ≤ ‖(f x).2 - (f y).2‖ ∧
      (b - ε) * ‖x.2 - y.2‖ ≤ ‖(f x).2 - (f y).2‖ := by
  let z := x-y
  let d := f x-f y
  have hz : ‖z‖ = ‖z.2‖ := max_eq_right hc
  have h := hf x hx y hy
  change ‖d - L z‖ ≤ ε * ‖z‖ at h
  rw [hz] at h
  have h₁ := (norm_fst_le (d - L z)).trans h
  have h₂ := (norm_snd_le (d - L z)).trans h
  change ‖d.1 - (L z).1‖ ≤ ε * ‖z.2‖ at h₁
  change ‖d.2 - (L z).2‖ ≤ ε * ‖z.2‖ at h₂
  obtain ⟨hs, hu⟩ := hlin z hc
  have hs' := norm_sub_norm_le d.1 (L z).1
  have hu' := norm_sub_norm_le (L z).2 d.2
  rw [norm_sub_rev] at hu'
  change ‖d.1‖ ≤ ‖d.2‖ ∧ (b - ε) * ‖z.2‖ ≤ ‖d.2‖
  constructor
  · linarith [mul_le_mul_of_nonneg_right hgap (norm_nonneg z.2)]
  · linarith

/-- A strict derivative with a spectral gap in product coordinates gives a
local trapping-null theorem without invoking a center-stable manifold. -/
theorem exists_ball_trapped_null [MeasurableSpace C] [MeasurableSpace U]
    [BorelSpace C] [BorelSpace U] [SecondCountableTopology C] [SecondCountableTopology U]
    (μ : Measure C) (ν : Measure U) [NullSingletonClass ν]
    {f : C × U → C × U} {L : (C × U) →L[ℝ] (C × U)} {p : C × U}
    (hf : Measurable f) (hd : HasStrictFDerivAt f L p)
    {a b : ℝ} (hab : a < b) (hb : 1 < b)
    (hlin : ∀ z : C × U, ‖z.1‖ ≤ ‖z.2‖ →
      ‖(L z).1‖ ≤ a * ‖z.2‖ ∧ b * ‖z.2‖ ≤ ‖(L z).2‖) :
    ∃ r > 0, μ.prod ν (trapped f (Metric.ball p r)) = 0 := by
  let ε : ℝ≥0 := ⟨min (b-a) (b-1)/4, by positivity⟩
  have hε : 0 < ε := by
    change 0 < min (b-a) (b-1)/4
    exact div_pos (lt_min (sub_pos.mpr hab) (sub_pos.mpr hb)) (by norm_num)
  obtain ⟨s, hs, happrox⟩ := hd.approximates_deriv_on_nhds (Or.inr hε)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, hr, trapped_null μ ν hf Metric.isOpen_ball.measurableSet
    (b := b-ε) (R := r+r) ?_ ?_ ?_⟩
  · change 1 < b - min (b-a) (b-1)/4
    linarith [min_le_right (b-a) (b-1)]
  · intro x hx y hy
    apply (norm_snd_le (x-y)).trans
    rw [← dist_eq_norm]
    exact (dist_triangle x p y).trans (add_le_add (Metric.mem_ball.mp hx).le
      (by simpa only [dist_comm] using (Metric.mem_ball.mp hy).le))
  · apply cone_step_of_approx (happrox.mono_set hrs) _ hlin
    change a + 2 * (min (b-a) (b-1)/4) ≤ b
    linarith [min_le_left (b-a) (b-1)]

end HebbianTrappedFibers
