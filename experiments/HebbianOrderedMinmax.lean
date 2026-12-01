import Mathlib

/-! Min-max compression estimates for every ordered real Hermitian eigenvalue,
including repeated eigenvalues, in the official raw-vector coordinates. -/
namespace HebbianOrderedMinmax

open Matrix

variable {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}

noncomputable def ordered (hM : M.IsHermitian) (i : Fin k) : ℝ :=
  hM.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i)

theorem ordered_antitone (hM : M.IsHermitian) : Antitone (ordered hM) :=
  fun _ _ h => hM.eigenvalues₀_antitone h

private noncomputable def perm (k : ℕ) : Fin k ≃ Fin k :=
  (finCongr (Fintype.card_fin k).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))))

private theorem perm_value (hM : M.IsHermitian) (i : Fin k) :
    hM.eigenvalues (perm k i)=ordered hM i := by simp [Matrix.IsHermitian.eigenvalues,perm,ordered]

private noncomputable def cols {l : ℕ} (hM : M.IsHermitian) (p : Fin l ↪ Fin k) :
    Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun a i => (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) a (perm k (p i))

private theorem cols_orth {l : ℕ} (hM : M.IsHermitian) (p : Fin l ↪ Fin k) :
    (cols hM p)ᵀ*cols hM p=1 := by
  let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
  have hU : Uᵀ*U=1 := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,U] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  ext i j
  change (Uᵀ*U) (perm k (p i)) (perm k (p j)) = _
  rw [hU]
  simp [Matrix.one_apply]

private theorem cols_eigen {l : ℕ} (hM : M.IsHermitian) (p : Fin l ↪ Fin k) :
    M*cols hM p = cols hM p * diagonal (fun i => ordered hM (p i)) := by
  ext a i
  rw [Matrix.mul_diagonal]
  have he := congrFun (hM.mulVec_eigenvectorBasis (perm k (p i))) a
  rw [perm_value] at he
  change _ = _ * ordered hM (p i)
  rw [mul_comm]
  exact he

private theorem cols_dot {l : ℕ} (hM : M.IsHermitian) (p : Fin l ↪ Fin k) (v w : Fin l → ℝ) :
    ((cols hM p)*ᵥv) ⬝ᵥ ((cols hM p)*ᵥw) = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,cols_orth,Matrix.one_mulVec]

private theorem cols_apply {l : ℕ} (hM : M.IsHermitian) (p : Fin l ↪ Fin k) (v : Fin l → ℝ) :
    M*ᵥ((cols hM p)*ᵥv) = (cols hM p)*ᵥ(fun j => ordered hM (p j)*v j) := by
  rw [Matrix.mulVec_mulVec,cols_eigen,← Matrix.mulVec_mulVec]
  congr 1
  funext j
  exact Matrix.mulVec_diagonal _ _ _

private def initialIndices (i : Fin k) : Fin (i.val+1) ↪ Fin k :=
  ⟨fun j => ⟨j.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun t : Fin k => t.val) h)⟩

noncomputable def topSpace (hM : M.IsHermitian) (i : Fin k) : Submodule ℝ (Fin k → ℝ) :=
  LinearMap.range (Matrix.toLin' (cols hM (initialIndices i)))

theorem topSpace_finrank (hM : M.IsHermitian) (i : Fin k) :
    Module.finrank ℝ (topSpace hM i) = i.val+1 := by
  let C := cols hM (initialIndices i)
  have hl : Function.LeftInverse (Matrix.toLin' Cᵀ) (Matrix.toLin' C) := by
    intro v
    change Cᵀ*ᵥ(C*ᵥv)=v
    rw [Matrix.mulVec_mulVec,cols_orth,Matrix.one_mulVec]
  rw [topSpace,LinearMap.finrank_range_of_inj hl.injective]
  simp

theorem topSpace_rayleigh (hM : M.IsHermitian) (i : Fin k) {v : Fin k → ℝ}
    (hv : v ∈ topSpace hM i) : ordered hM i*(v ⬝ᵥ v) ≤ v ⬝ᵥ (M*ᵥv) := by
  obtain ⟨w,rfl⟩ := hv
  let C := cols hM (initialIndices i)
  change ordered hM i*((C*ᵥw) ⬝ᵥ (C*ᵥw)) ≤ (C*ᵥw) ⬝ᵥ (M*ᵥ(C*ᵥw))
  dsimp only [C]
  rw [cols_apply,cols_dot,cols_dot]
  simp only [dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hle := ordered_antitone hM (show initialIndices i j ≤ i by change j.val ≤ i.val; omega)
  nlinarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (w j))]

theorem ordered_pos (hp : M.PosDef) (i : Fin k) : 0 < ordered hp.isHermitian i := by
  rw [← perm_value]
  exact hp.eigenvalues_pos _

/-- The inverse-square Rayleigh bound on the top i+1 spectral subspace. -/
theorem topSpace_inverse_sq (hp : M.PosDef) (i : Fin k) {v : Fin k → ℝ}
    (hv : v ∈ topSpace hp.isHermitian i) :
    ((M⁻¹*ᵥv) ⬝ᵥ (M⁻¹*ᵥv)) ≤ (ordered hp.isHermitian i)⁻¹^2*(v ⬝ᵥ v) := by
  let h := hp.isHermitian
  let p := initialIndices i
  let C := cols h p
  obtain ⟨w,rfl⟩ := hv
  let u (j : Fin (i.val+1)) := (ordered h (p j))⁻¹*w j
  have hMu : M*ᵥ(C*ᵥu)=C*ᵥw := by
    rw [cols_apply]
    congr 1
    funext j
    dsimp only [u]
    rw [← mul_assoc,mul_inv_cancel₀ (ordered_pos hp _).ne',one_mul]
  have hi : M⁻¹*ᵥ(C*ᵥw)=C*ᵥu := by
    rw [← hMu,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit),
      Matrix.one_mulVec]
  change ((M⁻¹*ᵥ(C*ᵥw)) ⬝ᵥ (M⁻¹*ᵥ(C*ᵥw))) ≤ (ordered h i)⁻¹^2*((C*ᵥw) ⬝ᵥ (C*ᵥw))
  rw [hi,cols_dot,cols_dot]
  simp only [dotProduct,Finset.mul_sum,u]
  apply Finset.sum_le_sum
  intro j _
  have hle := ordered_antitone h (show p j ≤ i by change j.val ≤ i.val; omega)
  have hh := inv_anti₀ (ordered_pos hp i) hle
  have hsq := pow_le_pow_left₀ (inv_pos.mpr (ordered_pos hp (p j))).le hh 2
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (w j))]

/-- Variational lower bound at an arbitrary subspace of dimension greater
than the eigenvalue's zero-based position. -/
theorem le_ordered_of_subspace (hM : M.IsHermitian) (i : Fin k) (V : Submodule ℝ (Fin k → ℝ))
    {m : ℝ} (hdim : i.val < Module.finrank ℝ V)
    (hR : ∀ v ∈ V, m*(v ⬝ᵥ v) ≤ v ⬝ᵥ (M*ᵥv)) : m ≤ ordered hM i := by
  let p := Function.Embedding.refl (Fin k)
  let C := cols hM p
  let get : V →ₗ[ℝ] (Fin i.val → ℝ) := LinearMap.pi fun j =>
    ((LinearMap.proj (⟨j.val,by omega⟩ : Fin k)).comp (Matrix.toLin' Cᵀ)).comp V.subtype
  have hn : ¬Function.Injective get := by
    intro hin
    have := LinearMap.finrank_le_finrank_of_injective hin
    simp only [Module.finrank_pi,Fintype.card_fin] at this
    omega
  obtain ⟨v₁,v₂,hget,hne⟩ := Function.not_injective_iff.mp hn
  let v : Fin k → ℝ := v₁.val-v₂.val
  have hV : v ∈ V := V.sub_mem v₁.property v₂.property
  have hnv : v ≠ 0 := fun hh => hne (Subtype.ext (sub_eq_zero.mp hh))
  let w := Cᵀ*ᵥv
  have hC : C*Cᵀ=1 := mul_eq_one_comm.mp (cols_orth hM p)
  have hv : C*ᵥw=v := by change C*ᵥ(Cᵀ*ᵥv)=v; rw [Matrix.mulVec_mulVec,hC,Matrix.one_mulVec]
  have hzero (j : Fin k) (hj : j < i) : w j=0 := by
    let a : Fin i.val := ⟨j.val,hj⟩
    have hget' := congrFun hget a
    change (Cᵀ*ᵥv₁.val) j = (Cᵀ*ᵥv₂.val) j at hget'
    simpa only [w,v,Matrix.mulVec_sub,Pi.sub_apply,sub_eq_zero] using hget'
  have hupper : v ⬝ᵥ (M*ᵥv) ≤ ordered hM i*(v ⬝ᵥ v) := by
    rw [← hv,cols_apply,cols_dot,cols_dot]
    simp only [dotProduct,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < i
    · simp [hzero j hj]
    · have hh := ordered_antitone hM (le_of_not_gt hj)
      change w j*(ordered hM j*w j) ≤ ordered hM i*(w j*w j)
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (w j))]
  exact le_of_mul_le_mul_right (hR v hV |>.trans hupper)
    (lt_of_le_of_ne (show 0 ≤ v ⬝ᵥ v from Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)) (Ne.symm (mt dotProduct_self_eq_zero.mp hnv)))

theorem ordered_mono {N : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (h : (N-M).PosSemidef) (i : Fin k) : ordered hM i ≤ ordered hN i := by
  apply le_ordered_of_subspace hN i (topSpace hM i) (by rw [topSpace_finrank]; omega)
  intro v hv
  apply (topSpace_rayleigh hM i hv).trans
  have hh := h.dotProduct_mulVec_nonneg v
  simpa only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,sub_nonneg] using hh

/-- The one-sided Weyl estimate with a uniform quadratic-form perturbation bound. -/
theorem ordered_le_add_of_form_le {N : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (i : Fin k) {c : ℝ}
    (hq : ∀ v, v ⬝ᵥ (N*ᵥv) ≤ v ⬝ᵥ (M*ᵥv)+c*(v ⬝ᵥ v)) :
    ordered hN i ≤ ordered hM i+c := by
  have h : ordered hN i-c ≤ ordered hM i := by
    apply le_ordered_of_subspace hM i (topSpace hN i) (by rw [topSpace_finrank]; omega)
    intro v hv
    linarith only [topSpace_rayleigh hN i hv,hq v]
  linarith

theorem ordered_add_scalar (hM : M.IsHermitian) (c : ℝ) (i : Fin k)
    (hN : (M+c • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian) :
    ordered hN i = ordered hM i+c := by
  have he (v : Fin k → ℝ) : v ⬝ᵥ ((M+c • 1)*ᵥv)=v ⬝ᵥ (M*ᵥv)+c*(v ⬝ᵥ v) := by
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  apply le_antisymm
  · exact ordered_le_add_of_form_le hM hN i (fun v => (he v).le)
  · have hh := ordered_le_add_of_form_le hN hM i (c:=-c) (fun v => by rw [he]; linarith)
    linarith

#print axioms ordered_add_scalar
#print axioms ordered_le_add_of_form_le
#print axioms topSpace_finrank
#print axioms topSpace_rayleigh
#print axioms topSpace_inverse_sq
#print axioms le_ordered_of_subspace
#print axioms ordered_mono

end HebbianOrderedMinmax
