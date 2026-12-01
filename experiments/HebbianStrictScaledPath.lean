import HebbianStrictScaledDivergence

namespace HebbianStrictScaledPath

open Matrix Filter Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat filterAt scaledField)

noncomputable def oldTime (τ s : ℝ) := τ*Real.log s

private theorem time_maps {τ : ℝ} (hτ : 0 < τ) : MapsTo (oldTime τ) (Ici 1) (Ici 0) :=
  fun _ hs => mul_nonneg hτ.le (Real.log_nonneg hs)

/-- Differentiate the time change directly on the closed half-line. -/
private theorem scale_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {y : E} {τ s : ℝ} (hτ : 0 < τ) (hs : 1 ≤ s)
    (hf : HasDerivWithinAt f y (Ici 0) (oldTime τ s)) :
    HasDerivWithinAt (fun u => u • f (oldTime τ u)) (τ • y + f (oldTime τ s)) (Ici 1) s := by
  have hpos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hlog : HasDerivWithinAt (oldTime τ) (τ*s⁻¹) (Ici 1) s :=
    ((Real.hasDerivAt_log hpos.ne').const_mul τ).hasDerivWithinAt
  have h := (hasDerivWithinAt_id s (Ici 1)).smul (hf.scomp s hlog (time_maps hτ))
  apply h.congr_deriv
  simp only [id_eq,Function.comp_apply,one_smul,smul_smul]
  rw [show s * (τ*s⁻¹) = τ by field_simp]

variable {τ : ℝ} {k n : ℕ} {A : Mat n n} {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

noncomputable def path (τ : ℝ) (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ)
    (s : ℝ) : State k n := (s • W (oldTime τ s), upper (s • Matrix.of (M (oldTime τ s))))

private theorem unpack_upper {N : Mat k k} (h : N.IsHermitian) : symOf (upper N) = N := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf,upper,hij]
  · simpa [symOf,upper,hij] using congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

theorem initial : path τ W M 1 = (W 0, upper (Matrix.of (M 0))) := by simp [path,oldTime]

theorem unpack_feedback (hτ : 0 < τ) (sol : IsSolution τ A W M) {s : ℝ} (hs : 1 ≤ s) :
    symOf (path τ W M s).2 = s • Matrix.of (M (oldTime τ s)) := by
  exact unpack_upper (((sol _ (time_maps hτ hs)).1.smul (lt_of_lt_of_le zero_lt_one hs)).isHermitian)

theorem feedback_posDef (hτ : 0 < τ) (sol : IsSolution τ A W M) {s : ℝ} (hs : 1 ≤ s) :
    (symOf (path τ W M s).2).PosDef := by
  rw [unpack_feedback hτ sol hs]
  exact (sol _ (time_maps hτ hs)).1.smul (lt_of_lt_of_le zero_lt_one hs)

/-- N⁻¹R is exactly the unscaled filter at τ log(s). -/
theorem filter_unchanged (hτ : 0 < τ) (sol : IsSolution τ A W M) {s : ℝ} (hs : 1 ≤ s) :
    filterAt (path τ W M s) = (Matrix.of (M (oldTime τ s)))⁻¹ * Matrix.of (W (oldTime τ s)) := by
  let B := Matrix.of (W (oldTime τ s))
  let Y := Matrix.of (M (oldTime τ s))
  let N := s • Y
  have hY : Y.PosDef := (sol _ (time_maps hτ hs)).1
  have hN : N.PosDef := hY.smul (lt_of_lt_of_le zero_lt_one hs)
  have hr : N*(Y⁻¹*B) = s • B := by
    change (s • Y)*(Y⁻¹*B) = s • B
    rw [Matrix.smul_mul,← Matrix.mul_assoc,Y.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit),Matrix.one_mul]
  rw [filterAt,unpack_feedback hτ sol hs]
  change N⁻¹ * (s • B) = Y⁻¹ * B
  rw [← hr,← Matrix.mul_assoc,N.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hN.isUnit),Matrix.one_mul]

/-- The official trajectory solves the time-dependent common-scaled equation on all of [1,∞),
including the one-sided derivative at its initial time. -/
theorem hasDerivWithinAt_path (hτ : 0 < τ) (sol : IsSolution τ A W M) {s : ℝ} (hs : 1 ≤ s) :
    HasDerivWithinAt (path τ W M) (HebbianStrictScaledDivergence.commonField τ s A (path τ W M s)) (Ici 1) s := by
  let t := oldTime τ s
  let Y := Matrix.of (M t)
  let B := Matrix.of (W t)
  let F := Y⁻¹ * B
  have ho := sol t (time_maps hτ hs)
  have hw := scale_derivative hτ hs ho.2.1
  have hm := scale_derivative hτ hs ho.2.2
  have hsym : (Y⁻¹)ᵀ = Y⁻¹ := (Matrix.isHermitian_iff_isSymm.mp ho.1.inv.isHermitian).eq
  have hspos := zero_lt_one.trans_le hs
  have hw' : τ • Matrix.of.symm (rhsW A B Y) + W t =
      ((1-2*τ)/s) • (s • W t) + (2*τ) • Matrix.of.symm (F*A) := by
    rw [smul_smul,div_mul_cancel₀ _ hspos.ne']
    change Matrix.of.symm (τ • rhsW A B Y + B) = _
    simp only [rhsW,smul_smul]
    ext i j
    change (τ*2)*((F*A) i j-B i j)+B i j = (1-2*τ)*B i j+(2*τ)*(F*A) i j
    ring
  have hm' : τ • Matrix.of.symm (rhsM τ A B Y) + M t =
      Matrix.of.symm (F*A*Fᵀ) := by
    change Matrix.of.symm (τ • rhsM τ A B Y + Y) = _
    simp only [rhsM,smul_smul,mul_inv_cancel₀ hτ.ne',one_smul,sub_add_cancel,
      F,Matrix.transpose_mul,hsym,Matrix.mul_assoc]
  change HasDerivWithinAt _ (τ • Matrix.of.symm (rhsW A B Y) + W t) _ _ at hw
  change HasDerivWithinAt _ (τ • Matrix.of.symm (rhsM τ A B Y) + M t) _ _ at hm
  rw [hw'] at hw
  rw [hm'] at hm
  rw [HebbianStrictScaledDivergence.commonField_apply]
  unfold HebbianEndpointTrueDivergence.gramAt
  rw [filter_unchanged hτ sol hs]
  apply hw.prodMk
  apply hasDerivWithinAt_pi.mpr
  intro ij
  exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hm ij.1.1) ij.1.2

end HebbianStrictScaledPath
