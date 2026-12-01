import HebbianEndpointSecant

namespace HebbianEndpointScaledPath

open Matrix Filter Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat filterAt scaledField)

noncomputable def oldTime (s : ℝ) := Real.log s / 2

private theorem time_maps : MapsTo oldTime (Ici 1) (Ici 0) :=
  fun _ hs => div_nonneg (Real.log_nonneg hs) (by norm_num)

/-- Differentiate the time change directly on the closed half-line. -/
private theorem scale_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {y : E} {s : ℝ} (hs : 1 ≤ s)
    (hf : HasDerivWithinAt f y (Ici 0) (oldTime s)) :
    HasDerivWithinAt (fun u => u • f (oldTime u)) ((1/2 : ℝ) • y + f (oldTime s)) (Ici 1) s := by
  have hpos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hlog : HasDerivWithinAt oldTime (s⁻¹ / 2) (Ici 1) s :=
    ((Real.hasDerivAt_log hpos.ne').div_const 2).hasDerivWithinAt
  have h := (hasDerivWithinAt_id s (Ici 1)).smul (hf.scomp s hlog time_maps)
  apply h.congr_deriv
  simp only [id_eq,Function.comp_apply,one_smul,smul_smul]
  rw [show s * (s⁻¹ / 2) = 1 / 2 by field_simp]

variable {k n : ℕ} {A : Mat n n} {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

noncomputable def path (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ)
    (s : ℝ) : State k n := (s • W (oldTime s), upper (s • Matrix.of (M (oldTime s))))

private theorem unpack_upper {N : Mat k k} (h : N.IsHermitian) : symOf (upper N) = N := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf,upper,hij]
  · simpa [symOf,upper,hij] using congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

theorem initial : path W M 1 = (W 0, upper (Matrix.of (M 0))) := by simp [path,oldTime]

theorem unpack_feedback (sol : IsSolution (1/2) A W M) {s : ℝ} (hs : 1 ≤ s) :
    symOf (path W M s).2 = s • Matrix.of (M (oldTime s)) := by
  exact unpack_upper (((sol _ (time_maps hs)).1.smul (lt_of_lt_of_le zero_lt_one hs)).isHermitian)

theorem feedback_posDef (sol : IsSolution (1/2) A W M) {s : ℝ} (hs : 1 ≤ s) :
    (symOf (path W M s).2).PosDef := by
  rw [unpack_feedback sol hs]
  exact (sol _ (time_maps hs)).1.smul (lt_of_lt_of_le zero_lt_one hs)

/-- N⁻¹R is exactly the unscaled filter at log(s)/2. -/
theorem filter_unchanged (sol : IsSolution (1/2) A W M) {s : ℝ} (hs : 1 ≤ s) :
    filterAt (path W M s) = (Matrix.of (M (oldTime s)))⁻¹ * Matrix.of (W (oldTime s)) := by
  let B := Matrix.of (W (oldTime s))
  let Y := Matrix.of (M (oldTime s))
  let N := s • Y
  have hY : Y.PosDef := (sol _ (time_maps hs)).1
  have hN : N.PosDef := hY.smul (lt_of_lt_of_le zero_lt_one hs)
  have hr : N*(Y⁻¹*B) = s • B := by
    change (s • Y)*(Y⁻¹*B) = s • B
    rw [Matrix.smul_mul,← Matrix.mul_assoc,Y.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit),Matrix.one_mul]
  rw [filterAt,unpack_feedback sol hs]
  change N⁻¹ * (s • B) = Y⁻¹ * B
  rw [← hr,← Matrix.mul_assoc,N.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hN.isUnit),Matrix.one_mul]

/-- The physical endpoint solution solves the rescaled autonomous system on all of [1,∞),
including the one-sided derivative at its initial time. -/
theorem hasDerivWithinAt_path (sol : IsSolution (1/2) A W M) {s : ℝ} (hs : 1 ≤ s) :
    HasDerivWithinAt (path W M) (scaledField A (path W M s)) (Ici 1) s := by
  let t := oldTime s
  let Y := Matrix.of (M t)
  let B := Matrix.of (W t)
  let F := Y⁻¹ * B
  have ho := sol t (time_maps hs)
  have hw := scale_derivative hs ho.2.1
  have hm := scale_derivative hs ho.2.2
  have hsym : (Y⁻¹)ᵀ = Y⁻¹ := (Matrix.isHermitian_iff_isSymm.mp ho.1.inv.isHermitian).eq
  have hw' : (1/2 : ℝ) • Matrix.of.symm (rhsW A B Y) + W t = Matrix.of.symm (F*A) := by
    change Matrix.of.symm ((1/2 : ℝ) • rhsW A B Y + B) = _
    simp only [rhsW,smul_smul,show (1/2 : ℝ)*2=1 by norm_num,one_smul,sub_add_cancel]
    rfl
  have hm' : (1/2 : ℝ) • Matrix.of.symm (rhsM (1/2) A B Y) + M t =
      Matrix.of.symm (F*A*Fᵀ) := by
    change Matrix.of.symm ((1/2 : ℝ) • rhsM (1/2) A B Y + Y) = _
    simp only [rhsM,smul_smul,show (1/2 : ℝ)*(1/2 : ℝ)⁻¹=1 by norm_num,one_smul,sub_add_cancel,
      F,Matrix.transpose_mul,hsym,Matrix.mul_assoc]
  change HasDerivWithinAt _ ((1/2 : ℝ) • Matrix.of.symm (rhsW A B Y) + W t) _ _ at hw
  change HasDerivWithinAt _ ((1/2 : ℝ) • Matrix.of.symm (rhsM (1/2) A B Y) + M t) _ _ at hm
  rw [hw'] at hw
  rw [hm'] at hm
  unfold scaledField
  rw [filter_unchanged sol hs]
  apply hw.prodMk
  apply hasDerivWithinAt_pi.mpr
  intro ij
  exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hm ij.1.1) ij.1.2

end HebbianEndpointScaledPath
