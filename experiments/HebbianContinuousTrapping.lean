import Mathlib

namespace HebbianContinuousTrapping

open Set MeasureTheory Filter
open scoped Topology NNReal RealInnerProductSpace

variable {C U : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Starting points of all forward trajectories that stay in S. -/
def trapped (F : C × U → C × U) (S : Set (C × U)) : Set (C × U) :=
  {x | ∃ f : ℝ → C × U, f 0 = x ∧ ∀ t ≥ 0, f t ∈ S ∧ HasDerivWithinAt f (F (f t)) (Ici 0) t}

def splitEnergy (x : C × U) := ‖x.2‖^2-‖x.1‖^2

def splitPairing (x y : C × U) := 2*(⟪x.2,y.2⟫-⟪x.1,y.1⟫)

/-- Every pair of forever-trapped trajectories obeys a Lipschitz graph estimate. -/
theorem trapped_difference {F : C × U → C × U} {S : Set (C × U)} {r R : ℝ} (hr : 0 < r)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x.2-y.2‖ ≤ R)
    (hsign : ∀ x ∈ S, ∀ y ∈ S, r * splitEnergy (x-y) ≤ splitPairing (x-y) (F x-F y))
    {x y : C × U} (hx : x ∈ trapped F S) (hy : y ∈ trapped F S) : ‖x.2-y.2‖ ≤ ‖x.1-y.1‖ := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨g,rfl,hg⟩ := hy
  let d (t : ℝ) := f t-g t
  let w (t : ℝ) := F (f t)-F (g t)
  let H (t : ℝ) := Real.exp (-r*t)*splitEnergy (d t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt H
      (Real.exp (-r*t)*(splitPairing (d t) (w t)-r*splitEnergy (d t))) (Ici 0) t := by
    have hh : HasDerivWithinAt d (w t) (Ici 0) t := ((hf t ht).2.sub (hg t ht).2)
    have hc := ((ContinuousLinearMap.fst ℝ C U).hasFDerivAt.comp_hasDerivWithinAt t hh).norm_sq
    have hu := ((ContinuousLinearMap.snd ℝ C U).hasFDerivAt.comp_hasDerivWithinAt t hh).norm_sq
    have he := ((hasDerivWithinAt_id t (Ici 0)).const_mul (-r)).exp
    apply (he.mul (hu.sub hc)).congr_deriv
    change Real.exp (-r*t)*(-r*1)*(‖(d t).2‖^2-‖(d t).1‖^2) +
      Real.exp (-r*t)*(2*⟪(d t).2,(w t).2⟫-2*⟪(d t).1,(w t).1⟫) =
      Real.exp (-r*t)*(2*(⟪(d t).2,(w t).2⟫-⟪(d t).1,(w t).1⟫)-r*(‖(d t).2‖^2-‖(d t).1‖^2))
    ring
  have hmon : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    intro t ht
    have h := interior_subset ht
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hsign _ (hf t h).1 _ (hg t h).1))
  have hle (t : ℝ) (ht : 0 ≤ t) : splitEnergy (d 0) ≤ Real.exp (-r*t)*R^2 := by
    have hh := hmon (a := 0) (b := t) (by simp) ht ht
    simp only [H,mul_zero,Real.exp_zero,one_mul] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hb := hdiam _ (hf t ht).1 _ (hg t ht).1
    dsimp only [d,splitEnergy,Prod.snd_sub,Prod.fst_sub]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2, sq_nonneg ‖(f t).1-(g t).1‖]
  have hlim : Tendsto (fun t : ℝ => Real.exp (-r*t)*R^2) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
    simpa [Function.comp_def,neg_mul] using hh.mul_const (R^2)
  have hz : splitEnergy (d 0) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.2 ⟨0,hle⟩)
  change ‖(f 0).2-(g 0).2‖^2-‖(f 0).1-(g 0).1‖^2 ≤ 0 at hz
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) (sub_nonpos.mp hz)

private theorem pairing_lower (x y : C × U) : -(4*‖x‖*‖y‖) ≤ splitPairing x y := by
  have hc := (abs_real_inner_le_norm x.1 y.1).trans
    (mul_le_mul (norm_fst_le x) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _))
  have hu := (abs_real_inner_le_norm x.2 y.2).trans
    (mul_le_mul (norm_snd_le x) (norm_snd_le y) (norm_nonneg _) (norm_nonneg _))
  unfold splitPairing
  linarith [(abs_le.mp hu).1,(abs_le.mp hc).2]

variable [FiniteDimensional ℝ U] [MeasurableSpace C] [MeasurableSpace U]
  [BorelSpace C] [BorelSpace U] [SecondCountableTopology U]

/-- Even a potentially nonmeasurable collection of trapped solution initial points
is outer-null: its graph extends to a continuous graph with singleton sections. -/
theorem trapped_null (μ : Measure C) (ν : Measure U) [NullSingletonClass ν]
    {F : C × U → C × U} {S : Set (C × U)} {r R : ℝ} (hr : 0 < r)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x.2-y.2‖ ≤ R)
    (hsign : ∀ x ∈ S, ∀ y ∈ S, r * splitEnergy (x-y) ≤ splitPairing (x-y) (F x-F y)) :
    μ.prod ν (trapped F S) = 0 := by
  classical
  let D : Set C := {x | ∃ u, (x,u) ∈ trapped F S}
  let f (x : C) : U := if h : ∃ u, (x,u) ∈ trapped F S then h.choose else 0
  have hf {x : C} (hx : x ∈ D) : (x,f x) ∈ trapped F S := by
    change ∃ u, (x,u) ∈ trapped F S at hx
    dsimp only [f]
    rw [dif_pos hx]
    exact hx.choose_spec
  have hlip : LipschitzOnWith 1 f D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using trapped_difference hr hdiam hsign (hf hx) (hf hy)
  obtain ⟨g,hg,hfg⟩ := hlip.extend_finite_dimension
  let G : Set (C × U) := {z | z.2 = g z.1}
  have hG : MeasurableSet G := (isClosed_eq continuous_snd (hg.continuous.comp continuous_fst)).measurableSet
  have hnull : μ.prod ν G = 0 := by
    apply Measure.measure_prod_null_of_ae_null hG
    exact Eventually.of_forall fun x => by simp [G]
  apply measure_mono_null _ hnull
  intro z hz
  have hx : z.1 ∈ D := ⟨z.2,hz⟩
  have hh := trapped_difference hr hdiam hsign hz (hf hx)
  have he : z.2 = f z.1 := by
    have hz' : ‖z.2 - f z.1‖ ≤ 0 := by simpa using hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz')
  exact he.trans (hfg hx)

/-- A strictly differentiable vector field with a positive margin in the signed
quadratic inequality has an outer-null local trapped set, in physical continuous time. -/
theorem local_trapped_null (μ : Measure C) (ν : Measure U) [NullSingletonClass ν]
    {F : C × U → C × U} {L : (C × U) →L[ℝ] (C × U)} {p : C × U}
    (hd : HasStrictFDerivAt F L p) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hL : ∀ z, r*splitEnergy z + δ*‖z‖^2 ≤ splitPairing z (L z)) :
    ∃ R > 0, μ.prod ν (trapped F (Metric.ball p R)) = 0 := by
  let ε : ℝ≥0 := ⟨δ/4,by positivity⟩
  have he : 0 < ε := show 0 < δ/4 by positivity
  obtain ⟨s,hs,ha⟩ := hd.approximates_deriv_on_nhds (Or.inr he)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨R,hR,trapped_null μ ν hr (R := R+R) ?_ ?_⟩
  · intro x hx y hy
    have hh := (norm_snd_le (x-y)).trans ((dist_eq_norm x y) ▸ dist_triangle x p y)
    exact hh.trans (add_le_add (Metric.mem_ball.mp hx).le (dist_comm y p ▸ (Metric.mem_ball.mp hy).le))
  · intro x hx y hy
    let z := x-y
    let d := F x-F y
    let e := d-L z
    have hb : ‖e‖ ≤ ε*‖z‖ := ha x (hsub hx) y (hsub hy)
    have hsplit : splitPairing z d = splitPairing z (L z)+splitPairing z e := by
      simp only [e,splitPairing,Prod.snd_sub,Prod.fst_sub,inner_sub_right]
      ring
    have he' := (mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*‖z‖ by positivity))
    have hε : (ε:ℝ)=δ/4 := rfl
    rw [hε] at he'
    change r*splitEnergy z ≤ splitPairing z d
    rw [hsplit]
    linarith only [hL z, pairing_lower z e, he']

/-- Dissipativity on the first component and strict expansion on the second imply
the signed inequality, including arbitrary neutral directions in the first component. -/
theorem local_trapped_null_of_split (μ : Measure C) (ν : Measure U) [NullSingletonClass ν]
    {F : C × U → C × U} {L : (C × U) →L[ℝ] (C × U)} {p : C × U}
    (hd : HasStrictFDerivAt F L p) {b : ℝ} (hb : 0 < b)
    (hC : ∀ z, ⟪z.1,(L z).1⟫ ≤ 0)
    (hU : ∀ z, b*‖z.2‖^2 ≤ ⟪z.2,(L z).2⟫) :
    ∃ R > 0, μ.prod ν (trapped F (Metric.ball p R)) = 0 := by
  apply local_trapped_null μ ν hd hb hb
  intro z
  have hnorm : ‖z‖^2 ≤ ‖z.1‖^2+‖z.2‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h|h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖z.1‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖z.2‖]
  unfold splitEnergy splitPairing
  linarith [mul_le_mul_of_nonneg_left hnorm hb.le,hC z,hU z]

end HebbianContinuousTrapping
