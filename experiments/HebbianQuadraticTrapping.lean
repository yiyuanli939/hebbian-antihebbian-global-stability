import Mathlib

/-! A quadratic differential inequality for secants of a nonlinear flow.
The bilinear form need not be symmetric and the ambient norm is arbitrary. -/
namespace HebbianQuadraticTrapping

open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same forward-trajectory condition as the official physical trapped set. -/
def trapped (F : E → E) (S : Set E) : Set E :=
  {x | ∃ f : ℝ → E, f 0=x ∧ ∀ t ≥ 0, f t ∈ S ∧ HasDerivWithinAt f (F (f t)) (Ici 0) t}

/-- The boundedness of the quadratic form on differences and a positive
exponential lower growth bound force pairwise nonpositivity. -/
theorem pair_nonpos_of_secants (B : E →L[ℝ] E →L[ℝ] ℝ) {F : E → E} {S : Set E}
    {r C : ℝ} (hr : 0 < r)
    (hb : ∀ x ∈ S, ∀ y ∈ S, B (x-y) (x-y) ≤ C)
    (hsec : ∀ x ∈ S, ∀ y ∈ S, r*B (x-y) (x-y) ≤ B (F x-F y) (x-y)+B (x-y) (F x-F y))
    {x y : E} (hx : x ∈ trapped F S) (hy : y ∈ trapped F S) :
    B (x-y) (x-y) ≤ 0 := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨g,rfl,hg⟩ := hy
  let z t := f t-g t
  let w t := F (f t)-F (g t)
  let H t := Real.exp (-r*t)*B (z t) (z t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt H
      (Real.exp (-r*t)*(B (w t) (z t)+B (z t) (w t)-r*B (z t) (z t))) (Ici 0) t := by
    have hz : HasDerivWithinAt z (w t) (Ici 0) t := (hf t ht).2.sub (hg t ht).2
    have hq := (B.hasFDerivAt.comp_hasDerivWithinAt t hz).clm_apply hz
    have he := ((hasDerivWithinAt_id t (Ici 0)).const_mul (-r)).exp
    apply (he.mul hq).congr_deriv
    change Real.exp (-r*t)*(-r*1)*B (z t) (z t) +
      Real.exp (-r*t)*(B (w t) (z t)+B (z t) (w t)) = _
    ring
  have hmon : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    intro t ht
    have ht' := interior_subset ht
    exact mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (hsec _ (hf t ht').1 _ (hg t ht').1))
  have hup (t : ℝ) (ht : 0 ≤ t) : B (z 0) (z 0) ≤ Real.exp (-r*t)*C := by
    have h := hmon (a:=0) (b:=t) (by simp) ht ht
    simp only [H,mul_zero,Real.exp_zero,one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hb _ (hf t ht).1 _ (hg t ht).1) (Real.exp_pos _).le)
  have hlim : Tendsto (fun t : ℝ => Real.exp (-r*t)*C) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
    simpa [Function.comp_def,neg_mul] using hh.mul_const C
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.2 ⟨0,hup⟩)

/-- At a strictly differentiable point one positive coercivity margin for the
linearized quadratic inequality absorbs both nonlinear secant-error terms. -/
theorem local_pair_nonpos (B : E →L[ℝ] E →L[ℝ] ℝ) {F : E → E} {L : E →L[ℝ] E}
    {p : E} (hd : HasStrictFDerivAt F L p) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hL : ∀ z, r*B z z+c*‖z‖^2 ≤ B (L z) z+B z (L z)) :
    ∃ R > 0, ∀ x ∈ trapped F (Metric.ball p R), ∀ y ∈ trapped F (Metric.ball p R),
      B (x-y) (x-y) ≤ 0 := by
  let K := 1+2*‖B‖
  have hK : 0 < K := by dsimp [K]; positivity
  let ε : ℝ≥0 := ⟨c/K,(div_pos hc hK).le⟩
  have hε : 0 < ε := show 0 < c/K from div_pos hc hK
  obtain ⟨s,hs,ha⟩ := hd.approximates_deriv_on_nhds (Or.inr hε)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨R,hR,?_⟩
  intro x hx y hy
  apply pair_nonpos_of_secants B hr (C:=‖B‖*(R+R)^2) ?_ ?_ hx hy
  · intro a ha b hb
    have hdist : ‖a-b‖ ≤ R+R := by
      rw [← dist_eq_norm]
      exact (dist_triangle a p b).trans (add_le_add (Metric.mem_ball.mp ha).le
        (dist_comm b p ▸ (Metric.mem_ball.mp hb).le))
    have hv := (le_abs_self (B (a-b) (a-b))).trans (B.le_opNorm₂ (a-b) (a-b))
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (norm_nonneg B)
    nlinarith only [hv,hq]
  · intro a ha' b hb'
    let z := a-b
    let w := F a-F b
    let e := w-L z
    have he : ‖e‖ ≤ ε*‖z‖ := ha a (hsub ha') b (hsub hb')
    have hwe : w = L z+e := by dsimp only [e]; abel
    have hb1 := (neg_le_of_abs_le (B.le_opNorm₂ e z))
    have hb2 := (neg_le_of_abs_le (B.le_opNorm₂ z e))
    have hco : 2*‖B‖*‖z‖*‖e‖ ≤ c*‖z‖^2 := by
      have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*‖B‖*‖z‖ by positivity)
      have h₂ : 2*‖B‖*(ε:ℝ) ≤ c := by
        change 2*‖B‖*(c/K) ≤ c
        calc 2*‖B‖*(c/K) ≤ K*(c/K) := mul_le_mul_of_nonneg_right
              (by dsimp [K]; linarith) (div_pos hc hK).le
             _ = c := by field_simp
      nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖z‖)]
    change r*B z z ≤ B w z+B z w
    rw [hwe,map_add,map_add]
    change r*B z z ≤ (B (L z) z+B e z)+(B z (L z)+B z e)
    have hh := hL z
    change -(‖B‖*‖e‖*‖z‖) ≤ B e z at hb1
    change -(‖B‖*‖z‖*‖e‖) ≤ B z e at hb2
    linarith only [hh,hb1,hb2,hco]

#print axioms pair_nonpos_of_secants
#print axioms local_pair_nonpos

end HebbianQuadraticTrapping
