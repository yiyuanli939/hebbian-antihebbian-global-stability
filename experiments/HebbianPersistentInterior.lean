import HebbianClosedPersistence

/-!
# From feedback persistence to a compact interior tail

The exceptional set is measured in the official raw coordinates for W and
the independent upper-triangular entries of M. The covariance need only
have a single eigenvalue with an orthonormal k-frame of eigenvectors.
-/

namespace HebbianPersistentInterior

open Matrix Set Filter MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability HebbianClosedPersistence

variable {k n : ℕ} {τ μ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

abbrev State (k n : ℕ) := (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)

/-- A bounded Gram trace bounds every matrix entry. -/
private theorem entry_box {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ) {C : ℝ}
    (h : (B * Bᵀ).trace ≤ C) :
    (Matrix.of.symm B) ∈ Icc (fun _ _ => -(1+C)) (fun _ _ => 1+C) := by
  change (∑ i, ∑ j, B i j * B i j) ≤ C at h
  have hentry (i : Fin a) (j : Fin b) : B i j * B i j ≤ C := by
    have hrow : ∑ j, B i j * B i j ≤ ∑ i, ∑ j, B i j * B i j :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun m _ => mul_self_nonneg (B l m))) (Finset.mem_univ i)
    exact (Finset.single_le_sum (fun l _ => mul_self_nonneg (B i l)) (Finset.mem_univ j)).trans (hrow.trans h)
  constructor <;> intro i j
  · change -(1+C) ≤ B i j
    nlinarith [hentry i j, sq_nonneg (B i j + 1)]
  · change B i j ≤ 1+C
    nlinarith [hentry i j, sq_nonneg (B i j - 1)]

/-- Positive feedback tail and bounded traces give a single compact set
contained in the SPD domain and containing the entire late trajectory. -/
theorem compact_tail_of_floor (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hℓ : 0 < ℓ)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (floor : TailFloor τ ℓ M) :
    ∃ K : Set (State k n), IsCompact K ∧ (∀ z ∈ K, (Matrix.of z.2).PosDef) ∧
      ∀ᶠ t in atTop, (W t, M t) ∈ K := by
  obtain ⟨C,_,hC⟩ := CodexHebbianUniformBounds.uniform_trace_bounds hτ hhalf hA sol
  obtain ⟨T,hT,hle⟩ := floor
  let c := 2*τ*ℓ*(1-Real.exp (-1))
  have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  let box : Set (State k n) :=
    Icc (fun _ _ => -(1+C)) (fun _ _ => 1+C) ×ˢ Icc (fun _ _ => -(1+C)) (fun _ _ => 1+C)
  let symm : Set (State k n) := {z | (Matrix.of z.2)ᵀ = Matrix.of z.2}
  let reg : Set (State k n) := ⋂ v : Fin k → ℝ, {z | c*(v ⬝ᵥ v) ≤ v ⬝ᵥ ((Matrix.of z.2) *ᵥ v)}
  have bcomp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have symclosed : IsClosed symm := by
    apply isClosed_eq (f := fun z : State k n => (Matrix.of z.2)ᵀ) (g := fun z => Matrix.of z.2)
    · exact (continuous_snd : Continuous (fun z : State k n => Matrix.of z.2)).matrix_transpose
    · exact continuous_snd
  have regclosed : IsClosed reg := by
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    exact continuous_const.dotProduct ((continuous_snd : Continuous (fun z : State k n =>
      Matrix.of z.2)).matrix_mulVec continuous_const)
  refine ⟨(box ∩ symm) ∩ reg, (bcomp.inter_right symclosed).inter_right regclosed, ?_, ?_⟩
  · intro z hz
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hz.1.2)
    intro v hv
    have hq := (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hv
    simp only [star_trivial, Matrix.one_mulVec] at hq ⊢
    exact (mul_pos hc hq).trans_le (mem_iInter.mp hz.2 v)
  · apply eventually_atTop.2
    refine ⟨T+τ, fun t ht => ?_⟩
    have hTt : T ≤ t := by linarith
    have h0 := hT.trans hTt
    have hM := (sol t h0).1
    have hmT := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
    have bounds := hC t h0
    refine ⟨⟨⟨entry_box (Matrix.of (W t)) bounds.1,
      entry_box (Matrix.of (M t)) (by rw [hmT]; exact bounds.2)⟩, hmT⟩, mem_iInter.mpr ?_⟩
    intro v
    have he : Real.exp (-(t-T)/τ) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ hτ).mpr (by linarith))
    have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    have hsmall : c ≤ 2*τ*ℓ*(1-Real.exp (-(t-T)/τ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)
    exact (mul_le_mul_of_nonneg_right hsmall hn).trans (hle t hTt v)

/-- Almost every initial condition of an input with one k-fold eigenvalue
has an interior-precompact tail for every solution through that condition. -/
theorem ae_eigenvolume_interior (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {E : Matrix (Fin n) (Fin k) ℝ} (hμ : 0 < μ) (hE : A*E = μ • E) (hIso : Eᵀ*E = 1) :
    ∀ᵐ p : (Fin k → Fin n → ℝ) × (UT k → ℝ),
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = p.1 →
        ∃ K : Set (State k n), IsCompact K ∧ (∀ z ∈ K, (Matrix.of z.2).PosDef) ∧
          ∀ᶠ t in atTop, (W t,M t) ∈ K := by
  obtain ⟨b,hb,hlo⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  filter_upwards [ae_eigenvolume_tail hτ hhalf hA hμ hE hIso hb hlo] with p hp
  intro W M sol hW
  exact compact_tail_of_floor hτ hhalf hb hA sol (hp W M sol hW)

end HebbianPersistentInterior
