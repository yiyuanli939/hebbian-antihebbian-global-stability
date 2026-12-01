import ClaudeHebbianEndgame
import HebbianUniformBounds
import HebbianCompactPointLimit

/-!
# Pointwise Interior Convergence for Hebbian/Anti-Hebbian Dynamics

Proves `ClaudeHebbianEndgame.InteriorConvergence` for all `1 ≤ k < n`, all `A.PosDef`,
and all `0 < τ ≤ 1 / 2`: every solution with an eventual uniform positive feedback floor
`ClaudeHebbianEndgame.HasFloor M` stays in a compact SPD box `K` on a late tail (combining
the floor with `HebbianUniformBounds.exists_uniform_trace_bounds`), and therefore converges
to a single positive-definite equilibrium by `HebbianCompactPointLimit.compact_interior_point_limit`.
-/

namespace HebbianInteriorPointConvergence

open Matrix Set Filter Topology
open OMA.S_aist_hebbian_antihebbian_global_stability

private theorem exists_quadratic_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x) := by
  let H := ∑ i : Fin n, ∑ j : Fin n, |A i j|
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨H + 1, by linarith, fun x => ?_⟩
  let Q := x ⬝ᵥ x
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hi (i : Fin n) : x i * x i ≤ Q :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hij (i j : Fin n) : |x i| * |x j| ≤ Q := by
    nlinarith [sq_abs (x i), sq_abs (x j), hi i, hi j, sq_nonneg (|x i| - |x j|)]
  have hentry (i j : Fin n) : x i * (A i j * x j) ≤ |A i j| * Q := by
    calc x i * (A i j * x j) ≤ |x i * (A i j * x j)| := le_abs_self _
      _ = |A i j| * (|x i| * |x j|) := by simp only [abs_mul]; ring
      _ ≤ |A i j| * Q := mul_le_mul_of_nonneg_left (hij i j) (abs_nonneg _)
  calc x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, x i * (A i j * x j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| * Q :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = H * Q := by simp only [H, Finset.sum_mul]
    _ ≤ (H + 1) * Q := by nlinarith

private theorem entry_box_of_trace {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) {C : ℝ}
    (h : (X * Xᵀ).trace ≤ C) :
    Matrix.of.symm X ∈ Icc (fun _ _ => -(1 + C)) (fun _ _ => 1 + C) := by
  have hsum : ∑ i : Fin a, ∑ j : Fin b, X i j * X i j ≤ C := by
    simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] using h
  have hentry (i : Fin a) (j : Fin b) : X i j * X i j ≤ C := by
    have hrow : ∑ l : Fin b, X i l * X i l ≤ ∑ r : Fin a, ∑ l : Fin b, X r l * X r l :=
      Finset.single_le_sum
        (fun r _ => Finset.sum_nonneg fun l _ => mul_self_nonneg (X r l)) (Finset.mem_univ i)
    exact (Finset.single_le_sum (fun l _ => mul_self_nonneg (X i l)) (Finset.mem_univ j)).trans
      (hrow.trans hsum)
  constructor <;> intro i j
  · change -(1 + C) ≤ X i j
    nlinarith [hentry i j, sq_nonneg (X i j + 1)]
  · change X i j ≤ 1 + C
    nlinarith [hentry i j, sq_nonneg (X i j - 1)]

/-- Eventual positive feedback floor and global uniform trace bounds confine a late tail of any
official solution with `0 < τ ≤ 1 / 2` to a compact subset of the positive-definite domain. -/
theorem compact_interior_tail_of_floor {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hfloor : ClaudeHebbianEndgame.HasFloor M) :
    ∃ K : Set (HebbianPhysicalPath.State k n),
      IsCompact K ∧ (∀ z ∈ K, (Matrix.of z.2).PosDef) ∧
      ∀ᶠ t in atTop, (W t, M t) ∈ K := by
  obtain ⟨b, hb, T₀, hT₀, hlow⟩ := hfloor
  obtain ⟨L, hL, hLA⟩ := exists_quadratic_upper A
  obtain ⟨C_W, C_M, _, htr⟩ :=
    HebbianUniformBounds.exists_uniform_trace_bounds hτ hτ2 hL hA hLA sol
  let C : ℝ := max (max C_W C_M) 0
  have hCW : C_W ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCM : C_M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  let box : Set (HebbianPhysicalPath.State k n) :=
    Icc (fun _ _ => -(1 + C)) (fun _ _ => 1 + C) ×ˢ
    Icc (fun _ _ => -(1 + C)) (fun _ _ => 1 + C)
  let symm : Set (HebbianPhysicalPath.State k n) := {z | (Matrix.of z.2)ᵀ = Matrix.of z.2}
  let reg : Set (HebbianPhysicalPath.State k n) :=
    ⋂ v : Fin k → ℝ, {z | b * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Matrix.of z.2) *ᵥ v)}
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hsymm_closed : IsClosed symm := by
    apply isClosed_eq
      (f := fun z : HebbianPhysicalPath.State k n => (Matrix.of z.2)ᵀ)
      (g := fun z => Matrix.of z.2)
    · exact (continuous_snd : Continuous (fun z : HebbianPhysicalPath.State k n =>
        Matrix.of z.2)).matrix_transpose
    · exact continuous_snd
  have hreg_closed : IsClosed reg := by
    apply isClosed_iInter; intro v
    apply isClosed_le continuous_const
    exact continuous_const.dotProduct
      ((continuous_snd : Continuous (fun z : HebbianPhysicalPath.State k n =>
        Matrix.of z.2)).matrix_mulVec continuous_const)
  refine ⟨(box ∩ symm) ∩ reg, (hbox_comp.inter_right hsymm_closed).inter_right hreg_closed, ?_, ?_⟩
  · intro z hz
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hz.1.2)
    intro v hv
    have hq := (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hv
    simp only [star_trivial, Matrix.one_mulVec] at hq ⊢
    exact (mul_pos hb hq).trans_le (mem_iInter.mp hz.2 v)
  · refine eventually_atTop.mpr ⟨T₀, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := hT₀.trans ht
    have hMt : (Matrix.of (M t)).PosDef := (sol t ht0).1
    have hMT : (Matrix.of (M t))ᵀ = Matrix.of (M t) :=
      (Matrix.isHermitian_iff_isSymm.mp hMt.isHermitian).eq
    have htr_t := htr t ht0
    have hlow_t := hlow t ht
    refine ⟨⟨⟨entry_box_of_trace (Matrix.of (W t)) (htr_t.1.trans hCW),
      entry_box_of_trace (Matrix.of (M t)) (by rw [hMT]; exact htr_t.2.1.trans hCM)⟩, hMT⟩,
      mem_iInter.mpr ?_⟩
    intro v
    have hnn := hlow_t.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
    exact sub_nonneg.mp hnn

/-- Every official Hebbian/anti-Hebbian solution with `0 < τ ≤ 1 / 2` and an eventual uniform
positive feedback floor converges to a single point `(W*, M*)` with `M*` positive definite. -/
theorem interior_convergence : ClaudeHebbianEndgame.InteriorConvergence := by
  intro n k hk hkn A hA _ _ τ hτ hτ2 W M sol hfloor
  obtain ⟨K, hK_comp, hK_pd, htail⟩ := compact_interior_tail_of_floor hτ hτ2 hA sol hfloor
  obtain ⟨p, hp_lim, hp_pd, _, _⟩ :=
    HebbianCompactPointLimit.compact_interior_point_limit
      (by omega : 0 < k) (by omega : 0 < n) hA hτ hτ2 sol hK_comp hK_pd htail
  exact ⟨p.1, p.2, hp_lim, hp_pd⟩

#print axioms compact_interior_tail_of_floor
#print axioms interior_convergence

end HebbianInteriorPointConvergence
