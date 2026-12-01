import OMAStatements.S_aist_hebbian_antihebbian_global_stability

/-! Quantitative polar normalization of a rectangular row frame. With positive
row Gram matrix, its displacement is no larger than the original Gram error
in the Frobenius norm, uniformly down to arbitrarily small positive eigenvalues. -/

namespace HebbianFrameCorrection

open Matrix

variable {k n : ℕ}

private theorem scalar_polar (x : ℝ) (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ - 1) * x * ((Real.sqrt x)⁻¹ - 1) ≤ (x-1)*(x-1) := by
  let y := Real.sqrt x
  have hy : 0 < y := Real.sqrt_pos.mpr hx
  have hsq : y^2 = x := Real.sq_sqrt hx.le
  change (y⁻¹-1)*x*(y⁻¹-1) ≤ _
  have h1 : (y⁻¹-1)*x*(y⁻¹-1) = (1-y)^2 := by
    rw [← hsq]
    field_simp [hy.ne']
  have h2 : (x-1)*(x-1) = (1-y)^2*(1+y)^2 := by rw [← hsq]; ring
  rw [h1,h2]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg y])

/-- The polar normalization can be chosen as a symmetric left
multiplier. Its row Gram matrix is exactly one, and it preserves every
right-side input subspace that supported the original frame. -/
theorem exists_row_normalization (E : Matrix (Fin k) (Fin n) ℝ) (hp : (E*Eᵀ).PosDef) :
    ∃ B : Matrix (Fin k) (Fin k) ℝ, Bᵀ=B ∧
      (B*E)*(B*E)ᵀ=1 ∧
      ((B*E-E)*(B*E-E)ᵀ).trace ≤ ((E*Eᵀ-1)*(E*Eᵀ-1)).trace := by
  let d := hp.isHermitian.eigenvalues
  let b := fun i => (Real.sqrt (d i))⁻¹
  let U := hp.isHermitian.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  let D := diagonal d
  let B := diagonal b
  have hG : E*Eᵀ = L D := by
    simpa only [L,U,D,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using
      hp.isHermitian.spectral_theorem
  have htr (Z : Matrix (Fin k) (Fin k) ℝ) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hbi (i : Fin k) : b i*d i*b i=1 := by
    have hdi : 0 < d i := hp.eigenvalues_pos i
    have hs := Real.sqrt_pos.mpr hdi
    have he := Real.sq_sqrt hdi.le
    change (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹ = 1
    nth_rw 2 [← he]
    field_simp
  have hBD : B*D*B=1 := by
    simp only [B,D,Matrix.diagonal_mul_diagonal,hbi,Matrix.diagonal_one]
  have hbpos : B.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (fun i =>
    inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hbT : (L B)ᵀ = L B :=
    (Matrix.isHermitian_iff_isSymm.mp (hbpos.mul_mul_conjTranspose_same
      (U : Matrix (Fin k) (Fin k) ℝ)).isHermitian).eq
  refine ⟨L B,hbT,?_,?_⟩
  · rw [transpose_mul,hbT,← Matrix.mul_assoc,Matrix.mul_assoc (L B) E,hG,
      ← map_mul,← map_mul,hBD,map_one]
  · have he : L B*E - E = (L B-1)*E := by rw [Matrix.sub_mul,Matrix.one_mul]
    rw [he,transpose_mul,transpose_sub,hbT,transpose_one,← Matrix.mul_assoc,
      Matrix.mul_assoc (L B-1) E,hG]
    have hs : L B - 1 = L (B-1) := by rw [map_sub,map_one]
    have hs' : L D - 1 = L (D-1) := by rw [map_sub,map_one]
    rw [hs,hs',← map_mul,← map_mul,← map_mul,htr,htr]
    have hdia : (1 : Matrix (Fin k) (Fin k) ℝ) = diagonal (fun _ => 1) :=
      Matrix.diagonal_one.symm
    simp only [B,D,hdia,Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    exact Finset.sum_le_sum fun i _ => scalar_polar (d i) (hp.eigenvalues_pos i)

/-- A Frobenius error less than one around the identity ensures positivity.
The statement includes singular Gram matrices in its domain. -/
theorem posDef_of_gram_error {H : Matrix (Fin k) (Fin k) ℝ} (hs : H.IsHermitian)
    (hsmall : ((H-1)*(H-1)).trace < 1) : H.PosDef := by
  let d := hs.eigenvalues
  let U := hs.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  have hH : H = L (diagonal d) := by
    simpa only [L,U,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hs.spectral_theorem
  have htr (Z : Matrix (Fin k) (Fin k) ℝ) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hdiff : H-1 = L (diagonal d - diagonal (fun _ => 1)) := by
    rw [hH,map_sub,Matrix.diagonal_one,map_one]
  rw [hdiff,← map_mul,htr] at hsmall
  simp only [Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal] at hsmall
  apply hs.posDef_iff_eigenvalues_pos.mpr
  intro i
  have h := Finset.single_le_sum
    (f:=fun j : Fin k => (d j-1)*(d j-1)) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  change 0 < d i
  nlinarith only [h.trans_lt hsmall,sq_nonneg (d i)]

/-- If the new frame is supported in the proposed reducing projector, then
sufficiently small Frobenius displacement forces its projector to equal the
proposed one. No rank calculation or continuity of a frame choice is needed. -/
theorem same_supported_projection {J P : Matrix (Fin n) (Fin n) ℝ}
    (hJ : Jᵀ=J) (hP : Pᵀ=P) (hJJ : J*J=J) (hPP : P*P=P)
    (hPJ : P*J=P) (hsmall : ((J-P)*(J-P)).trace < 1) : J=P := by
  have hJP : J*P=P := by
    simpa only [transpose_mul,hJ,hP] using congrArg Matrix.transpose hPJ
  let D := J-P
  have hD : Dᵀ=D := by simp only [D,transpose_sub,hJ,hP]
  have hDD : D*D=D := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul,hJJ,hPJ,hJP,hPP]
    abel
  let H := 1-D
  have hs : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (show H.IsSymm from by change Hᵀ=H; simp only [H,transpose_sub,transpose_one,hD])
  have he : H-1 = -D := by dsimp only [H]; abel
  have hp : H.PosDef := posDef_of_gram_error hs (by
    rw [he,neg_mul_neg]; exact hsmall)
  have hz : D*H=0 := by rw [show H=1-D from rfl, Matrix.mul_sub, Matrix.mul_one,hDD,sub_self]
  have hd : D=0 := by
    have h := congrArg (fun B => B*H⁻¹) hz
    have hu := (Matrix.isUnit_iff_isUnit_det H).mp hp.isUnit
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv H hu,Matrix.mul_one,Matrix.zero_mul] using h
  exact sub_eq_zero.mp hd

/-- A row-orthonormal frame with reducing input projector yields a positive
feedback matrix and an exact equilibrium for both original right-hand sides. -/
theorem equilibrium_of_reducing_frame (τ : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (U : Matrix (Fin k) (Fin n) ℝ) (ho : U*Uᵀ = 1)
    (hc : A*(Uᵀ*U) = (Uᵀ*U)*A) :
    let M := U*A*Uᵀ
    let W := M*U
    M.PosDef ∧ OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A W M=0 ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A W M=0 := by
  let M := U*A*Uᵀ
  have hi : Function.LeftInverse Uᵀ.vecMul U.vecMul := by
    intro x
    change (x ᵥ* U) ᵥ* Uᵀ = x
    rw [Matrix.vecMul_vecMul,ho,Matrix.vecMul_one]
  have hp : M.PosDef := by
    simpa only [M,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same hi.injective
  have hm : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit
  have hF : M⁻¹*(M*U) = U := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul M hdet,Matrix.one_mul]
  have hproj : U*(Uᵀ*U)=U := by rw [← Matrix.mul_assoc,ho,Matrix.one_mul]
  have hA' : U*A = M*U := by
    change U*A=(U*A*Uᵀ)*U
    calc U*A = (U*(Uᵀ*U))*A := by rw [hproj]
         _ = (U*A*Uᵀ)*U := by rw [Matrix.mul_assoc U (Uᵀ*U) A,← hc]; simp only [Matrix.mul_assoc]
  refine ⟨hp,?_,?_⟩
  · change (2:ℝ) • (M⁻¹*(M*U)*A - M*U)=0
    rw [hF,hA',sub_self,smul_zero]
  · change τ⁻¹ • (M⁻¹*(M*U)*A*(M*U)ᵀ*M⁻¹-M)=0
    rw [hF,transpose_mul,hm,← Matrix.mul_assoc (U*A) Uᵀ M]
    change τ⁻¹ • ((M*M)*M⁻¹-M)=0
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv M hdet,Matrix.mul_one,sub_self,smul_zero]

open scoped Matrix.Norms.Frobenius

theorem norm_sq_eq_trace (V : Matrix (Fin k) (Fin n) ℝ) : ‖V‖^2=(V*Vᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,← pow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Norm-form of polar normalization, with its positivity hypothesis supplied
by the original Gram error itself. -/
theorem normalize_near_identity (E : Matrix (Fin k) (Fin n) ℝ)
    (h : ‖E*Eᵀ-1‖ < 1) : ∃ B : Matrix (Fin k) (Fin k) ℝ, Bᵀ=B ∧
    (B*E)*(B*E)ᵀ=1 ∧ ‖B*E-E‖ ≤ ‖E*Eᵀ-1‖ := by
  have hsym : (E*Eᵀ-1)ᵀ=E*Eᵀ-1 := by simp only [transpose_sub,transpose_mul,
    transpose_transpose,transpose_one]
  have hs : (E*Eᵀ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (show (E*Eᵀ).IsSymm from by change (E*Eᵀ)ᵀ=_; rw [transpose_mul,transpose_transpose])
  have hgram : ‖E*Eᵀ-1‖^2 = ((E*Eᵀ-1)*(E*Eᵀ-1)).trace := by
    rw [norm_sq_eq_trace,hsym]
  have hsq : ‖E*Eᵀ-1‖^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 1+‖E*Eᵀ-1‖ by positivity)]
  have hp := posDef_of_gram_error hs (by rw [← hgram]; exact hsq)
  obtain ⟨B,hB,hu,he⟩ := exists_row_normalization E hp
  refine ⟨B,hB,hu,?_⟩
  exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (norm_nonneg _)
    (by rw [norm_sq_eq_trace,hgram]; exact he)

/-- A nearby orthogonal input projector can be lifted to an exact
orthonormal row frame with controlled displacement. The two explicit
smallness conditions hold on approach to the original projector. -/
theorem lift_nearby_projection (U : Matrix (Fin k) (Fin n) ℝ) (ho : U*Uᵀ=1)
    (J : Matrix (Fin n) (Fin n) ℝ) (hs : Jᵀ=J) (hj : J*J=J) :
    let δ := ‖J-Uᵀ*U‖
    let b := ‖U‖
    b^2*δ < 1 → (1+2*b*(b^2+b))*δ < 1 →
    ∃ V : Matrix (Fin k) (Fin n) ℝ, V*Vᵀ=1 ∧ Vᵀ*V=J ∧ ‖V-U‖ ≤ (b^2+b)*δ := by
  intro δ b hg hp
  let T := Uᵀ*U
  let Y := U*J
  have hUT : U*T = U := by change U*(Uᵀ*U)=U; rw [← Matrix.mul_assoc,ho,Matrix.one_mul]
  have hY : Y-U = U*(J-T) := by rw [Matrix.mul_sub,hUT]
  have hYG : Y*Yᵀ-1 = (U*(J-T))*Uᵀ := by
    simp only [Y,transpose_mul,hs,Matrix.mul_sub,hUT,Matrix.sub_mul,ho]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U J J,hj]
  have hYnorm : ‖Y-U‖ ≤ b*δ := by rw [hY]; exact Matrix.frobenius_norm_mul U (J-T)
  have hGnorm : ‖Y*Yᵀ-1‖ ≤ b^2*δ := by
    rw [hYG,pow_two]
    calc ‖U*(J-T)*Uᵀ‖ ≤ ‖U*(J-T)‖*‖Uᵀ‖ := Matrix.frobenius_norm_mul _ _
         _ ≤ (b*δ)*b := by rw [Matrix.frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
         _ = (b*b)*δ := by ring
  obtain ⟨B,_,hV,hn⟩ := normalize_near_identity Y (hGnorm.trans_lt hg)
  let V := B*Y
  change V*Vᵀ=1 at hV
  have hdist : ‖V-U‖ ≤ (b^2+b)*δ := by
    calc ‖V-U‖ ≤ ‖V-Y‖+‖Y-U‖ := by simpa only [dist_eq_norm] using dist_triangle V Y U
         _ ≤ b^2*δ+b*δ := add_le_add (hn.trans hGnorm) hYnorm
         _ = (b^2+b)*δ := by ring
  have hvnorm : ‖V‖ = b := by
    have he : ‖V‖^2 = ‖U‖^2 := by rw [norm_sq_eq_trace,norm_sq_eq_trace,hV,ho]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  let P := Vᵀ*V
  have hP : Pᵀ=P := by simp only [P,transpose_mul,transpose_transpose]
  have hPP : P*P=P := by
    change (Vᵀ*V)*(Vᵀ*V)=Vᵀ*V
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V Vᵀ V,hV,Matrix.one_mul]
  have hVJ : V*J=V := by simp only [V,Y,Matrix.mul_assoc,hj]
  have hPJ : P*J=P := by rw [show P=Vᵀ*V from rfl,Matrix.mul_assoc,hVJ]
  have hdiff : T-P = Uᵀ*(U-V)+(U-V)ᵀ*V := by
    simp only [T,P,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]; abel
  have hTP : ‖T-P‖ ≤ 2*b*‖V-U‖ := by
    rw [hdiff]
    calc ‖Uᵀ*(U-V)+(U-V)ᵀ*V‖ ≤ ‖Uᵀ*(U-V)‖+‖(U-V)ᵀ*V‖ := norm_add_le _ _
         _ ≤ ‖Uᵀ‖*‖U-V‖+‖(U-V)ᵀ‖*‖V‖ :=
           add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
         _ = 2*b*‖V-U‖ := by simp only [Matrix.frobenius_norm_transpose,norm_sub_rev U V,hvnorm,b]; ring
  have hnear : ‖J-P‖ < 1 := by
    have tri : ‖J-P‖ ≤ ‖J-T‖+‖T-P‖ := by simpa only [dist_eq_norm] using dist_triangle J T P
    have h := tri.trans (add_le_add (le_refl ‖J-T‖) hTP)
    have hm := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2*b by dsimp [b]; positivity)
    change ‖J-P‖ ≤ δ+2*b*‖V-U‖ at h
    nlinarith only [h,hm,hp]
  have he : ((J-P)*(J-P)).trace < 1 := by
    have hJP : (J-P)ᵀ=J-P := by rw [transpose_sub,hs,hP]
    have hh := norm_sq_eq_trace (J-P)
    rw [hJP] at hh
    rw [← hh]
    nlinarith only [mul_pos (sub_pos.mpr hnear) (show 0 < 1+‖J-P‖ by positivity)]
  exact ⟨V,hV,(same_supported_projection hs hP hj hPP hPJ he).symm,hdist⟩

/-- An error in the row frame propagates to simultaneous estimates for both
physical weights and feedback, through the intertwining and Gram residuals. -/
theorem physical_distance_bounds (E V : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    let M₀ := V*A*Vᵀ
    ‖M-M₀‖ ≤ ‖M‖*‖E*Eᵀ-1‖ + ‖E*A-M*E‖*‖E‖ + (‖E‖+‖V‖)*‖A‖*‖E-V‖ ∧
    ‖M*E-M₀*V‖ ≤ ‖M‖*‖E-V‖ + ‖M-M₀‖*‖V‖ := by
  intro M₀
  have h1 : M-E*A*Eᵀ = M*(1-E*Eᵀ) - (E*A-M*E)*Eᵀ := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]; abel
  have h2 : E*A*Eᵀ-M₀ = (E-V)*A*Eᵀ + (V*A)*(E-V)ᵀ := by
    simp only [M₀,Matrix.sub_mul,transpose_sub,Matrix.mul_sub]; abel
  have hat : ‖(E-V)*A*Eᵀ‖ ≤ ‖E-V‖*‖A‖*‖E‖ := by
    calc ‖(E-V)*A*Eᵀ‖ ≤ ‖(E-V)*A‖*‖Eᵀ‖ := Matrix.frobenius_norm_mul _ _
         _ ≤ ‖E-V‖*‖A‖*‖E‖ := by rw [Matrix.frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
  have hbt : ‖V*A*(E-V)ᵀ‖ ≤ ‖V‖*‖A‖*‖E-V‖ := by
    calc ‖V*A*(E-V)ᵀ‖ ≤ ‖V*A‖*‖(E-V)ᵀ‖ := Matrix.frobenius_norm_mul _ _
         _ ≤ ‖V‖*‖A‖*‖E-V‖ := by rw [Matrix.frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
  constructor
  · have ha : ‖M-E*A*Eᵀ‖ ≤ ‖M‖*‖E*Eᵀ-1‖ + ‖E*A-M*E‖*‖E‖ := by
      rw [h1]
      have hh := add_le_add (Matrix.frobenius_norm_mul M (1-E*Eᵀ))
        (Matrix.frobenius_norm_mul (E*A-M*E) Eᵀ)
      rw [norm_sub_rev 1 (E*Eᵀ),Matrix.frobenius_norm_transpose] at hh
      exact (norm_sub_le _ _).trans hh
    have hb : ‖E*A*Eᵀ-M₀‖ ≤ (‖E‖+‖V‖)*‖A‖*‖E-V‖ := by
      rw [h2]
      exact (norm_add_le _ _).trans ((add_le_add hat hbt).trans_eq (by ring))
    exact (show ‖M-M₀‖ ≤ ‖M-E*A*Eᵀ‖+‖E*A*Eᵀ-M₀‖ by
      simpa only [dist_eq_norm] using dist_triangle M (E*A*Eᵀ) M₀).trans (add_le_add ha hb)
  · have he : M*E-M₀*V = M*(E-V)+(M-M₀)*V := by
      simp only [Matrix.mul_sub,Matrix.sub_mul]; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))

#print axioms physical_distance_bounds
#print axioms lift_nearby_projection
#print axioms norm_sq_eq_trace
#print axioms normalize_near_identity
#print axioms exists_row_normalization
#print axioms posDef_of_gram_error
#print axioms same_supported_projection
#print axioms equilibrium_of_reducing_frame

end HebbianFrameCorrection
