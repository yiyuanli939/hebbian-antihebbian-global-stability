import HebbianEigenvolume

/-! # Strict determinant positivity on a finite variational interval

A lower bound on the trace suffices, even without continuity of the
coefficient. The proof uses the determinant differential equation at all
matrices, including singular ones.
-/

namespace HebbianFundamentalDetPositive

open Matrix Set

variable {m : ℕ}
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- A positive initial determinant stays positive. Only a trace lower bound
and the within-interval entrywise variational equation are required. -/
theorem det_pos_of_trace_lower {a b c : ℝ} {J L : ℝ → Mat m} (hab : a ≤ b)
    (hJa : 0 < (J a).det) (hc : ∀ t ∈ Icc a b, c ≤ (L t).trace)
    (hJ : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun s => J s i j) ((L t * J t) i j) (Icc a b) t) :
    0 < (J b).det := by
  let f (t : ℝ) := (J t).det
  have hf (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt f ((L t).trace * f t) (Icc a b) t :=
    HebbianEigenvolume.det_deriv_of_left_mul (hJ t ht)
  let w (t : ℝ) := Real.exp ((-2*c)*t) * f t ^ 2
  have hw (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt w
        (2 * ((L t).trace - c) * Real.exp ((-2*c)*t) * f t ^ 2) (Icc a b) t := by
    have he := (((hasDerivWithinAt_id t (Icc a b)).const_mul (-2*c)).exp)
    apply (he.mul ((hf t ht).pow 2)).congr_deriv
    simp only [id_eq, Pi.pow_apply]
    ring
  have hm : MonotoneOn w (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hw t ht).continuousWithinAt)
      (fun t ht => (hw t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr
      (hc t (interior_subset ht)))) (Real.exp_pos _).le) (sq_nonneg _)
  by_contra! hb
  have hfcont : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hab hfcont (show 0 ∈ Icc (f b) (f a) from ⟨hb,hJa.le⟩)
  have hwt := hm (left_mem_Icc.2 hab) ht ht.1
  have hwa : 0 < w a := mul_pos (Real.exp_pos _) (sq_pos_of_pos hJa)
  have hzero : w t = 0 := by simp [w,hz]
  linarith

/-- A fundamental solution starting from the identity preserves orientation
on every finite interval with continuous trace. The statement includes m=0. -/
theorem fundamental_det_pos {a b : ℝ} {J L : ℝ → Mat m} (hab : a ≤ b)
    (hJa : J a = 1) (hc : ContinuousOn (fun t => (L t).trace) (Icc a b))
    (hJ : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun s => J s i j) ((L t * J t) i j) (Icc a b) t) :
    0 < (J b).det := by
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hc
  apply det_pos_of_trace_lower (c := (L s).trace) hab _ (fun t ht => hs ht) hJ
  simp [hJa]

end HebbianFundamentalDetPositive
