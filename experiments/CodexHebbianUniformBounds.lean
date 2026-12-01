import HebbianGlobalBounds

/-!
Uniform bounds on both weight traces, directly for the project's solution predicate.
The barrier and its differential estimates are imported from the existing
HebbianGlobalBounds module. We supply the comparison, coercivity, and spectral
upper bound required to conclude a time-uniform bound on the two traces.
-/

namespace CodexHebbianUniformBounds

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability HebbianGlobalBounds

private theorem trace_power {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (h : M.IsHermitian) (s : ℕ) : (M^s).trace = ∑ i, (h.eigenvalues i)^s := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

private theorem cubic_cap {k : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosDef) :
    p*(M*M).trace - q*(M*M*M).trace ≤ (k : ℝ)*(p*(p/q)^2) := by
  have tr2 := trace_power h.isHermitian 2
  have tr3 := trace_power h.isHermitian 3
  simp only [pow_succ, pow_zero, one_mul] at tr2 tr3
  rw [tr2, tr3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have point (i : Fin k) : let x := h.isHermitian.eigenvalues i
                           p*(x*x) - q*(x*x*x) ≤ p*(p/q)^2 := by
    intro x
    have hx : 0 ≤ x := h.posSemidef.eigenvalues_nonneg i
    have hpq : 0 ≤ p/q := div_nonneg hp hq.le
    by_cases hsmall : x ≤ p/q
    · have h2 := mul_le_mul hsmall hsmall hx hpq
      nlinarith [mul_le_mul_of_nonneg_left h2 hp, mul_nonneg hq.le (pow_nonneg hx 3)]
    · have hlarge : p ≤ q*x := by
        have := (div_lt_iff₀ hq).mp (lt_of_not_ge hsmall)
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg x),
        mul_nonneg hp (sq_nonneg (p/q))]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)

private theorem gram_trace_nonneg {k n : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) :
    0 ≤ (W*Wᵀ).trace := by
  unfold Matrix.trace
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ ∑ j, W i j * W i j
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

private theorem exists_quadratic_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x) := by
  let H := ∑ i, ∑ j, |A i j|
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H+1, by linarith, ?_⟩
  intro x
  let Q := x ⬝ᵥ x
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hi (i : Fin n) : x i * x i ≤ Q :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hij (i j : Fin n) : |x i| * |x j| ≤ Q := by
    nlinarith [sq_abs (x i), sq_abs (x j), hi i, hi j, sq_nonneg (|x i| - |x j|)]
  have hentry (i j : Fin n) : x i * (A i j * x j) ≤ |A i j| * Q := by
    calc x i * (A i j * x j) ≤ |x i * (A i j * x j)| := le_abs_self _
      _ = |A i j| * (|x i| * |x j|) := by simp only [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hij i j) (abs_nonneg _)
  calc x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * (A i j * x j) := by
         simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
       _ ≤ ∑ i, ∑ j, |A i j| * Q := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
       _ = H * Q := by simp only [H, Finset.sum_mul]
       _ ≤ _ := by change H*Q ≤ (H+1)*Q; linarith

private theorem exp_comparison {f g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t)
    (hle : ∀ t, 0 ≤ t → g t + f t ≤ C) :
    ∀ t, 0 ≤ t → f t ≤ C + max (f 0 - C) 0 := by
  have hm : AntitoneOn (fun x => Real.exp x * (f x-C)) (Ici 0) := by
    have hh (t : ℝ) (ht : 0 ≤ t) :=
      (Real.hasDerivAt_exp t).hasDerivWithinAt.mul ((hd t ht).sub_const C)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hh t ht).continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).mono interior_subset)
    intro t ht
    have H := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le
      (sub_nonpos.mpr (hle t (interior_subset ht)))
    linarith
  intro t ht
  have H := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  simp only [Real.exp_zero, one_mul] at H
  by_cases hpos : 0 ≤ f t-C
  · have hh := mul_le_mul_of_nonneg_right ((Real.one_le_exp_iff).mpr ht) hpos
    linarith [le_max_left (f 0-C) 0]
  · linarith [le_max_right (f 0-C) 0]

/-- For fixed initial weights one finite constant controls both squared Frobenius norms
throughout the solution on the entire forward ray. -/
theorem uniform_trace_bounds {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      (Matrix.of (W t) * (Matrix.of (W t))ᵀ).trace ≤ C ∧
      (Matrix.of (M t) * Matrix.of (M t)).trace ≤ C := by
  obtain ⟨L,hL,hLA⟩ := exists_quadratic_upper A
  let X (t : ℝ) := Matrix.of (W t)
  let Y (t : ℝ) := Matrix.of (M t)
  let B (t : ℝ) := barrier τ L (X t) (Y t)
  let g (t : ℝ) := -4*((X t * (X t)ᵀ).trace - (Y t * Y t).trace) +
    (2/L)*((X t*A*(X t)ᵀ).trace - (Y t*Y t*Y t).trace)
  let p := 4-2*τ
  let q := 2/L - 2*τ/(3*L)
  let D := (k:ℝ) * (p*(p/q)^2)
  have hq : 0 < q := by
    dsimp [q]; field_simp [hL.ne']; nlinarith
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt B (g t) (Ici 0) t :=
    barrier_hasDerivWithinAt hτ hA sol ht
  have hle (t : ℝ) (ht : 0 ≤ t) : g t + B t ≤ D := by
    have h1 := barrier_deriv_le hL hLA (X t) (Y t)
    have h2 := cubic_cap p q (by dsimp [p]; linarith) hq (sol t ht).1
    change p * (Y t * Y t).trace - q*(Y t * Y t * Y t).trace ≤ D at h2
    dsimp only [B, barrier, g, p, q] at *
    nlinarith [gram_trace_nonneg (X t)]
  let P := 1+2*τ
  let Q := 2*τ/(3*L)
  let K := (k:ℝ)*(P*(P/Q)^2)
  let C := D + max (B 0-D) 0 + K
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  have hM := (sol t ht).1
  have hY : (Y t)ᵀ = Y t := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hy := gram_trace_nonneg (Y t)
  rw [hY] at hy
  have hx := gram_trace_nonneg (X t)
  have hbound := exp_comparison hd hle t ht
  have hpol := cubic_cap P Q (by dsimp [P]; positivity) (by dsimp [Q]; positivity) hM
  change P*(Y t*Y t).trace - Q*(Y t*Y t*Y t).trace ≤ K at hpol
  have hsum : (X t * (X t)ᵀ).trace + (Y t * Y t).trace ≤ C := by
    dsimp only [C, B, barrier, P, Q] at hbound hpol ⊢
    nlinarith
  exact ⟨(le_trans (by linarith : (X t*(X t)ᵀ).trace ≤ C) (le_max_left C 0)),
    (le_trans (by linarith : (Y t*Y t).trace ≤ C) (le_max_left C 0))⟩

end CodexHebbianUniformBounds
