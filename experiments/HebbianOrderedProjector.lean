import HebbianOrderedMinmax

/-! Orthogonal projections onto initial segments of the ordered eigenbasis,
with scalar Loewner estimates on the two separated spectral sectors. -/
namespace HebbianOrderedProjector

open Matrix HebbianOrderedMinmax

variable {k : ℕ} {M N : Matrix (Fin k) (Fin k) ℝ}

private noncomputable def orderIndex (k : ℕ) : Fin k ≃ Fin k :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))).symm.trans
    (finCongr (Fintype.card_fin k))

private theorem index_value (hM : M.IsHermitian) (j : Fin k) :
    ordered hM (orderIndex k j) = hM.eigenvalues j := by
  simp [orderIndex,ordered,Matrix.IsHermitian.eigenvalues]

private noncomputable def mask (k r : ℕ) (j : Fin k) : ℝ :=
  if (orderIndex k j).val < r then 1 else 0

private noncomputable def pick (k r : ℕ) : Matrix (Fin k) (Fin k) ℝ := diagonal (mask k r)

private noncomputable def unpick (k r : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal (fun j => 1-mask k r j)

private theorem unpick_eq (k r : ℕ) : unpick k r = 1-pick k r := by
  change diagonal (fun j => 1-mask k r j) = 1-diagonal (mask k r)
  rw [← Matrix.diagonal_one,← Matrix.diagonal_sub]

/-- The orthogonal projector for the first r directions of a sorted
orthonormal eigenbasis. Partial cuts through repeated levels are permitted. -/
noncomputable def projector (hM : M.IsHermitian) (r : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary (pick k r)

theorem transpose_projector (hM : M.IsHermitian) (r : ℕ) :
    (projector hM r)ᵀ=projector hM r := by
  let U := Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
  have hm : star (pick k r) = pick k r := by
    simp [pick,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
  change (U (pick k r))ᵀ=U (pick k r)
  simpa only [hm,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
    (map_star U (pick k r)).symm

theorem projector_idem (hM : M.IsHermitian) (r : ℕ) :
    projector hM r*projector hM r=projector hM r := by
  have hi : pick k r*pick k r=pick k r := by
    rw [pick,Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : (orderIndex k j).val<r <;> simp [mask,hj]
  unfold projector
  rw [← map_mul,hi]

theorem trace_projector_eq (hM : M.IsHermitian) (hN : N.IsHermitian) (r : ℕ) :
    (projector hM r).trace=(projector hN r).trace := by
  simp only [projector,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,Matrix.one_mul]

theorem commute_projector (hM : M.IsHermitian) (r : ℕ) :
    M*projector hM r=projector hM r*M := by
  let U := Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
  let D := diagonal hM.eigenvalues
  have he : M=U D := by
    simpa only [U,D,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hM.spectral_theorem
  change M*U (pick k r)=U (pick k r)*M
  rw [he,← map_mul,← map_mul]
  congr 1
  simp only [D,pick,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  exact mul_comm _ _

/-- A lower bound on the high eigenvalues gives M ≥ a P on the full
space, because the complementary eigenvalues are nonnegative. -/
theorem feedback_lower (hp : M.PosSemidef) (r : ℕ) {a : ℝ}
    (high : ∀ i : Fin k, i.val<r → a ≤ ordered hp.1 i) :
    (M-a • projector hp.1 r).PosSemidef := by
  let U := Unitary.conjStarAlgAut ℝ _ hp.1.eigenvectorUnitary
  let D := diagonal hp.1.eigenvalues
  have he : M=U D := by
    simpa only [U,D,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hp.1.spectral_theorem
  have hd : (D-a • pick k r).PosSemidef := by
    rw [show D=diagonal hp.1.eigenvalues from rfl,pick,← Matrix.diagonal_smul,Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro j
    by_cases hj : (orderIndex k j).val<r
    · have hh := high _ hj
      rw [index_value] at hh
      simpa [mask,hj] using sub_nonneg.mpr hh
    · simpa [mask,hj] using hp.eigenvalues_nonneg j
  have eq : U (D-a • pick k r)=M-a • projector hp.1 r := by rw [map_sub,map_smul,← he]; rfl
  rw [← eq]
  exact hd.mul_mul_conjTranspose_same _

/-- The low eigenvalue cap bounds the whole complementary compression,
with zero contribution on the high subspace. -/
theorem complement_upper (hM : M.IsHermitian) (r : ℕ) {d : ℝ}
    (low : ∀ i : Fin k, r ≤ i.val → ordered hM i ≤ d) :
    let P := projector hM r
    (d • (1-P)-(1-P)*M*(1-P)).PosSemidef := by
  let U := Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
  let D := diagonal hM.eigenvalues
  have he : M=U D := by
    simpa only [U,D,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hM.spectral_theorem
  have hu : U (unpick k r)=1-projector hM r := by rw [unpick_eq,map_sub,map_one]; rfl
  have hd : (d • unpick k r-unpick k r*D*unpick k r).PosSemidef := by
    simp only [D,unpick,← Matrix.diagonal_smul,Matrix.diagonal_mul_diagonal,Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff,Pi.smul_apply,smul_eq_mul]
    intro j
    by_cases hj : (orderIndex k j).val<r
    · simp [mask,hj]
    · have hh := low _ (Nat.le_of_not_gt hj)
      rw [index_value] at hh
      simpa [mask,hj] using sub_nonneg.mpr hh
  have eq : U (d • unpick k r-unpick k r*D*unpick k r)=
      d • (1-projector hM r)-(1-projector hM r)*M*(1-projector hM r) := by
    rw [map_sub,map_smul,map_mul,map_mul,hu,← he]
  change (d • (1-projector hM r)-(1-projector hM r)*M*(1-projector hM r)).PosSemidef
  rw [← eq]
  exact hd.mul_mul_conjTranspose_same _

#print axioms transpose_projector
#print axioms projector_idem
#print axioms trace_projector_eq
#print axioms commute_projector
#print axioms feedback_lower
#print axioms complement_upper

end HebbianOrderedProjector
