import HebbianPhysicalPath

namespace HebbianUnstableMode

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability HebbianPhysicalPath

variable {k n : ℕ} {τ μ γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    {u : Fin n → ℝ} {v : Fin k → ℝ}

private theorem inverse_mode (hp : M.PosDef) (hμ : μ ≠ 0) (hv : M *ᵥ v = μ • v) :
    M⁻¹ *ᵥ v = μ⁻¹ • v := by
  calc M⁻¹ *ᵥ v = μ⁻¹ • (M⁻¹ *ᵥ (μ • v)) := by rw [Matrix.mulVec_smul, inv_smul_smul₀ hμ]
       _ = μ⁻¹ • v := by rw [← hv, Matrix.mulVec_mulVec,
         Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit), Matrix.one_mulVec]

/-- Exact expansion of both physical right-hand sides along an omitted
input mode paired with a feedback eigenvector. The feedback correction
has no constant or linear term at the equilibrium. -/
theorem transverse_line (hp : M.PosDef) (hμ : μ ≠ 0) (hA : Aᵀ = A)
    (hu : A *ᵥ u = γ • u) (hv : M *ᵥ v = μ • v) (hw : W *ᵥ u = 0)
    (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0) (s : ℝ) :
    let V := vecMulVec v u
    rhsW A (W + s • V) M = (2 * (γ/μ-1) * s) • V ∧
    rhsM τ A (W + s • V) M = s^2 • (τ⁻¹ • (M⁻¹ * (V * A * Vᵀ) * M⁻¹)) := by
  let V := vecMulVec v u
  have hA' : u ᵥ* A = γ • u := by rw [← Matrix.mulVec_transpose, hA, hu]
  have hV : M⁻¹ * V * A = (γ/μ) • V := by
    dsimp only [V]
    rw [Matrix.mul_vecMulVec, inverse_mode hp hμ hv, Matrix.vecMulVec_mul, hA',
      Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, div_eq_mul_inv, mul_comm μ⁻¹]
  have hbase : M⁻¹ * W * A = W := sub_eq_zero.mp <|
    (smul_eq_zero.mp eW).resolve_left (by norm_num)
  have hl : W * A * Vᵀ = 0 := by
    dsimp only [V]
    rw [Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec,
      hu, Matrix.mulVec_smul, hw, smul_zero, Matrix.zero_vecMulVec]
  have hr : V * A * Wᵀ = 0 := by
    have h := congrArg Matrix.transpose hl
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.transpose_zero,
      Matrix.mul_assoc] using h
  have hcov : (W + s • V) * A * (W + s • V)ᵀ =
      W * A * Wᵀ + s^2 • (V * A * Vᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hl, hr, smul_zero, zero_add, add_zero, smul_smul, pow_two]
  constructor
  · change rhsW A (W+s • V) M = _
    rw [rhsW, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hbase, hV,
      add_sub_add_left_eq_sub, smul_smul, ← sub_smul, smul_smul]
    congr 1
    ring
  · change rhsM τ A (W+s • V) M = _
    have normalize_rhs (U : Matrix (Fin k) (Fin n) ℝ) :
        rhsM τ A U M = τ⁻¹ • (M⁻¹ * (U * A * Uᵀ) * M⁻¹ - M) := by
      simp only [rhsM, Matrix.mul_assoc]
    rw [normalize_rhs, hcov, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      add_sub_right_comm, smul_add, ← normalize_rhs W, eM, zero_add, smul_comm]

/-- A nonzero rank-one direction in the raw phase space. Rectangular
outer products permit different input and output dimensions. -/
theorem mode_ne_zero (hu : u ≠ 0) (hv : v ≠ 0) :
    ((Matrix.of.symm (vecMulVec v u), 0) : State k n) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  intro hz
  exact mul_ne_zero hi hj (congrArg (fun z : State k n => z.1 i j) hz)

/-- Directional derivative in the same raw state-space chart as the
official flow; the scalar multiplying this mode is strictly positive. -/
theorem positive_mode (hp : M.PosDef) (hμ : 0 < μ) (hgap : μ < γ) (hA : Aᵀ = A)
    (hu : A *ᵥ u = γ • u) (hv : M *ᵥ v = μ • v) (hw : W *ᵥ u = 0)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0) :
    let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
    let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
    let r := 2 * (γ/μ-1)
    d ≠ 0 ∧ 0 < r ∧ HasDerivAt (fun s : ℝ => field τ A (X+s • d)) (r • d) 0 := by
  let V := vecMulVec v u
  let R := 2 * (γ/μ-1)
  let C := τ⁻¹ • (M⁻¹ * (V * A * Vᵀ) * M⁻¹)
  refine ⟨mode_ne_zero hu₀ hv₀, mul_pos (by norm_num) (sub_pos.mpr ((one_lt_div hμ).mpr hgap)), ?_⟩
  have eq (s : ℝ) : field τ A ((Matrix.of.symm W, Matrix.of.symm M) +
      s • ((Matrix.of.symm V,0) : State k n)) =
      ((R*s) • Matrix.of.symm V, s^2 • Matrix.of.symm C) := by
    have hs := transverse_line hp hμ.ne' hA hu hv hw eW eM s
    change (Matrix.of.symm (rhsW A (W + s • V) (M + s • 0)),
      Matrix.of.symm (rhsM τ A (W + s • V) (M + s • 0))) = _
    simpa only [smul_zero, add_zero] using
      (show (Matrix.of.symm (rhsW A (W+s • V) M), Matrix.of.symm (rhsM τ A (W+s • V) M)) = _
        from Prod.ext (congrArg Matrix.of.symm hs.1) (congrArg Matrix.of.symm hs.2))
  have h1 : HasDerivAt (fun s : ℝ => (R*s) • Matrix.of.symm V) (R • Matrix.of.symm V) 0 := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (0:ℝ)).const_mul R).smul_const (Matrix.of.symm V))
  have h2 : HasDerivAt (fun s : ℝ => s^2 • Matrix.of.symm C) 0 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 2).smul_const (Matrix.of.symm C))
  change HasDerivAt (fun s : ℝ => field τ A ((Matrix.of.symm W, Matrix.of.symm M) +
    s • ((Matrix.of.symm V,0) : State k n))) (R • ((Matrix.of.symm V,0) : State k n)) 0
  rw [funext eq]
  simpa only [Prod.smul_mk, smul_zero] using h1.prodMk h2

private theorem det_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix (Fin k) (Fin k) ℝ} {x : E} (m : ℕ)
    (h : ∀ i j, ContDiffAt ℝ m (fun y => F y i j) x) :
    ContDiffAt ℝ m (fun y => (F y).det) x := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem product_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {F : E → Matrix (Fin a) (Fin b) ℝ} {G : E → Matrix (Fin b) (Fin c) ℝ}
    {x : E} {m : ℕ} (hf : ∀ i j, ContDiffAt ℝ m (fun y => F y i j) x)
    (hg : ∀ i j, ContDiffAt ℝ m (fun y => G y i j) x) (i : Fin a) (j : Fin c) :
    ContDiffAt ℝ m (fun y => (F y * G y) i j) x := by
  simp only [Matrix.mul_apply]
  fun_prop

/-- In the raw coordinates the physical field is smooth to any finite order
where feedback is positive-definite, by the entrywise adjugate formula. -/
theorem field_contDiffAt (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) {z : State k n}
    (hp : (Matrix.of z.2).PosDef) : ContDiffAt ℝ m (field τ A) z := by
  have hget (i j : Fin k) : ContDiffAt ℝ m (fun x : State k n => Matrix.of x.2 i j) z := by
    change ContDiffAt ℝ m (fun x : State k n => x.2 i j) z
    fun_prop
  have hd : ContDiffAt ℝ m (fun x : State k n => (Matrix.of x.2).det) z :=
    det_contDiffAt m hget
  have hi (i j : Fin k) : ContDiffAt ℝ m (fun x : State k n => (Matrix.of x.2)⁻¹ i j) z := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
    apply (hd.inv hp.det_pos.ne').mul
    apply det_contDiffAt
    intro a b
    simp only [Matrix.updateRow_apply]
    split <;> first | exact contDiffAt_const | exact hget _ _
  have hw (i : Fin k) (j : Fin n) :
      ContDiffAt ℝ m (fun y : State k n => Matrix.of y.1 i j) z := by
    change ContDiffAt ℝ m (fun y : State k n => y.1 i j) z
    fun_prop
  have ha (i j : Fin n) : ContDiffAt ℝ m (fun _ : State k n => A i j) z := contDiffAt_const
  have ht (i : Fin n) (j : Fin k) :
      ContDiffAt ℝ m (fun y : State k n => (Matrix.of y.1)ᵀ i j) z := hw j i
  have hwa := product_contDiffAt (product_contDiffAt hi hw) ha
  have hma := product_contDiffAt (product_contDiffAt hwa ht) hi
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (contDiffAt_const (c:=(2:ℝ))).mul ((hwa i j).sub (hw i j))
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (contDiffAt_const (c:=τ⁻¹)).mul ((hma i j).sub (hget i j))

/-- The actual Fréchet Jacobian of the physical field has a strictly
positive real eigenvalue on this rank-one direction. -/
theorem jacobian_positive_mode (hp : M.PosDef) (hμ : 0 < μ) (hgap : μ < γ) (hA : Aᵀ = A)
    (hu : A *ᵥ u = γ • u) (hv : M *ᵥ v = μ • v) (hw : W *ᵥ u = 0)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0) :
    let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
    let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
    let r := 2 * (γ/μ-1)
    d ≠ 0 ∧ 0 < r ∧ fderiv ℝ (field τ A) X d = r • d := by
  obtain ⟨hd,hr,he⟩ := positive_mode hp hμ hgap hA hu hv hw hu₀ hv₀ eW eM
  refine ⟨hd,hr,?_⟩
  let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
  let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
  have diff : DifferentiableAt ℝ (field τ A) X :=
    (field_contDiffAt τ A 1 (z:=X) hp).differentiableAt (by norm_num)
  exact (diff.lineDeriv_eq_fderiv (v:=d)).symm.trans he.deriv

#print axioms field_contDiffAt
#print axioms jacobian_positive_mode
#print axioms transverse_line
#print axioms mode_ne_zero
#print axioms positive_mode

end HebbianUnstableMode
