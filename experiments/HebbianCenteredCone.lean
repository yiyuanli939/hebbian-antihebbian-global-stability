import HebbianClosedPersistence

namespace HebbianCenteredCone

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianEndpointComparison HebbianClosedPersistence

variable {k n : ℕ} {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

def centeredDefect (τ c : ℝ) (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) :=
  X*Xᵀ - (2*τ) • ((Y-c • 1)*(Y-c • 1))

private def Q (v : Fin k → ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) : ℝ := v ⬝ᵥ (Y *ᵥ v)

private theorem centered_quad (c : ℝ) (X : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    Q v (centeredDefect τ c X Y) =
      Q v (HebbianCone.defect τ X Y) + 4*τ*c*Q v Y - 2*τ*c^2*(v ⬝ᵥ v) := by
  simp only [Q, centeredDefect, HebbianCone.defect, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

private theorem quadratic_deriv {D : ℝ → Matrix (Fin k) (Fin k) ℝ} {P : Matrix (Fin k) (Fin k) ℝ}
    {u : ℝ} (h : ∀ i j, HasDerivWithinAt (fun t => D t i j) (P i j) (Ici 0) u)
    (v : Fin k → ℝ) : HasDerivWithinAt (fun t => Q v (D t)) (Q v P) (Ici 0) u := by
  unfold Q Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).mul_const (v j)

private theorem feedback_deriv (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (v : Fin k → ℝ) :
    HasDerivWithinAt (fun s => Q v (Matrix.of (M s)))
      (τ⁻¹*(Q v (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)))-Q v (Matrix.of (M t)))) (Ici 0) t := by
  have hd := quadratic_deriv (D := fun t => Matrix.of (M t))
    (P := rhsM τ A (Matrix.of (W t)) (Matrix.of (M t))) (fun i j =>
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol t ht).2.2 i) j) v
  simpa only [Q, rhsM, feedbackDrive, Matrix.smul_mulVec, Matrix.sub_mulVec,
    dotProduct_smul, dotProduct_sub, smul_eq_mul] using hd

private theorem square_nonneg (Y : Matrix (Fin k) (Fin k) ℝ) (hs : Yᵀ = Y)
    (c : ℝ) (v : Fin k → ℝ) :
    0 ≤ Q v (Y*Y) - 2*c*Q v Y + c^2*(v ⬝ᵥ v) := by
  have h : 0 ≤ (Y *ᵥ v-c • v) ⬝ᵥ (Y *ᵥ v-c • v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have he : Q v (Y*Y) = (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
    rw [Q, ← Matrix.mulVec_mulVec, ← hs, Matrix.dotProduct_transpose_mulVec, hs]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (Y *ᵥ v) v] at h
  rw [he]
  dsimp only [Q]
  linarith

/-- Family of forward Loewner inequalities centered at c exp(-t/τ) I. -/
theorem weighted_centered_monotone (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {c : ℝ} (hc : 0 ≤ c) (v : Fin k → ℝ) :
    MonotoneOn (fun t => Real.exp (4*t) * (v ⬝ᵥ (centeredDefect τ (c*Real.exp (-t/τ))
      (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v))) (Ici 0) := by
  let Y (t : ℝ) := Matrix.of (M t)
  let X (t : ℝ) := Matrix.of (W t)
  let a (t : ℝ) := c*Real.exp (-t/τ)
  let E (t : ℝ) := Real.exp (4*t)
  let J (t : ℝ) := Q v (feedbackDrive A (X t) (Y t))
  let P (t : ℝ) := Q v (Y t*Y t) - 2*a t*Q v (Y t) + a t^2*(v ⬝ᵥ v)
  let f (t : ℝ) := E t * Q v (HebbianCone.defect τ (X t) (Y t)) +
    E t*(4*τ*a t*Q v (Y t)-2*τ*a t^2*(v ⬝ᵥ v))
  have heq : (fun t => Real.exp (4*t) * (v ⬝ᵥ (centeredDefect τ (c*Real.exp (-t/τ))
      (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v))) = f := by
    funext t
    change E t * Q v (centeredDefect τ (a t) (X t) (Y t)) = _
    rw [centered_quad]
    dsimp only [f]; ring
  rw [heq]
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f
      (E u*(4*(1-2*τ)*P u+4*a u*J u)) (Ici 0) u := by
    have hC := quadratic_deriv (D := fun t => E t • HebbianCone.defect τ (X t) (Y t))
      (P := (4*(1-2*τ)*E u) • (Y u * Y u))
      (fun i j => HebbianCone.weighted_defect_deriv hτ hA sol hu i j) v
    simp only [Q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hC
    have ha : HasDerivWithinAt a (-τ⁻¹*a u) (Ici 0) u := by
      apply ((((hasDerivWithinAt_id u (Ici 0)).neg.div_const τ).exp).const_mul c).congr_deriv
      dsimp [a, div_eq_mul_inv]; ring
    have hE : HasDerivWithinAt E (4*E u) (Ici 0) u := by
      apply (((hasDerivWithinAt_id u (Ici 0)).const_mul (4:ℝ)).exp).congr_deriv
      dsimp [E]; ring
    have hm := feedback_deriv sol hu v
    have h := hC.add (hE.mul (((ha.const_mul (4*τ)).mul hm).sub
      (((ha.pow 2).const_mul (2*τ)).mul_const (v ⬝ᵥ v))))
    apply h.congr_deriv
    change 4*(1-2*τ)*E u*Q v (Y u * Y u) +
      (4*E u*(4*τ*a u*Q v (Y u)-2*τ*a u^2*(v ⬝ᵥ v))+
      E u*((4*τ*(-τ⁻¹*a u)*Q v (Y u)+4*τ*a u*(τ⁻¹*(J u-Q v (Y u))))-
      2*τ*(2*a u^1*(-τ⁻¹*a u))*(v ⬝ᵥ v))) = E u*(4*(1-2*τ)*P u+4*a u*J u)
    dsimp only [P]
    field_simp [hτ.ne']
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
  intro u hu
  have hM := (sol u (interior_subset hu)).1
  have hP := square_nonneg (Y u) (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq (a u) v
  have hJ : 0 ≤ J u := by
    let F := (Y u)⁻¹*X u
    have hi := (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq
    have hg := (hA.posSemidef.mul_mul_conjTranspose_same F).dotProduct_mulVec_nonneg v
    simpa only [J, Q, feedbackDrive, F, star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, hi, Matrix.mul_assoc, X, Y] using hg
  have ha : 0 ≤ a u := mul_nonneg hc (Real.exp_pos _).le
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg
    (mul_nonneg (by linarith : 0 ≤ 4*(1-2*τ)) hP) (mul_nonneg (by positivity) hJ))

/-- The center may vary with the test direction, with one common margin and a finite upper bound. -/
theorem relative_gram_from_bounded_centers (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {B δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ v, ∃ c : ℝ, 0 ≤ c ∧ c ≤ B ∧ δ*(v ⬝ᵥ v) ≤ v ⬝ᵥ
      (centeredDefect τ c (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    ∃ β : ℝ, 0 < β ∧ ∀ t ≥ 0, ∀ v, β*(v ⬝ᵥ ((Matrix.of (M t)*Matrix.of (M t)) *ᵥ v)) ≤
      v ⬝ᵥ ((Matrix.of (W t)*(Matrix.of (W t))ᵀ) *ᵥ v) := by
  let β := min τ (δ/(2*(B^2+1)))
  have hβ : 0 < β := lt_min hτ (by positivity)
  have hβτ : β ≤ τ := min_le_left _ _
  have hβδ := (le_div_iff₀ (by positivity : 0 < 2*(B^2+1))).mp (show β ≤ δ/(2*(B^2+1)) from min_le_right _ _)
  have hcap : 2*β*B^2 ≤ δ := by linarith
  refine ⟨β,hβ,?_⟩
  intro t ht v
  obtain ⟨c,hc,hcB,hinit⟩ := h0 v
  have hcapc : 2*β*c^2 ≤ δ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hcB 2) (by positivity)).trans hcap
  let a := c*Real.exp (-t/τ)
  let Y := Matrix.of (M t)
  let X := Matrix.of (W t)
  let r := v ⬝ᵥ v
  let S := Q v (Y*Y)-2*a*Q v Y+a^2*r
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs := (Matrix.isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq
  have hS : 0 ≤ S := square_nonneg Y hs a v
  have hsquare : Q v (Y*Y) ≤ 2*S+2*a^2*r := by
    dsimp only [S, r]
    linarith [square_nonneg Y hs (2*a) v]
  have hrate : Real.exp (-t/τ)^2 ≤ Real.exp (-4*t) := by
    rw [pow_two, ← Real.exp_add, Real.exp_le_exp]
    have hd : 4*τ ≤ 2 := by linarith
    have hx := mul_le_mul_of_nonneg_right hd ht
    rw [← add_div, div_le_iff₀ hτ]; linarith
  have ha : 2*β*a^2 ≤ δ*Real.exp (-4*t) := by
    dsimp only [a]
    rw [mul_pow, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hrate (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcapc (Real.exp_pos _).le)
  have hmo := weighted_centered_monotone hτ hhalf hA sol hc v (a := 0) (b := t) (by simp) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul, neg_zero, zero_div, mul_one] at hmo
  have htime : Real.exp (-4*t)*(δ*r) ≤ Q v (centeredDefect τ a X Y) := by
    rw [show -4*t= -(4*t) by ring, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hinit.trans hmo
  have hid : Q v (centeredDefect τ a X Y) = Q v (X*Xᵀ) - 2*τ*S := by
    rw [centered_quad]
    simp only [S, Q, HebbianCone.defect, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, r]
    ring
  rw [hid] at htime
  change β*Q v (Y*Y) ≤ Q v (X*Xᵀ)
  linarith only [mul_le_mul_of_nonneg_left hsquare hβ.le,
    mul_le_mul_of_nonneg_right hβτ hS, mul_le_mul_of_nonneg_right ha hr, htime]

/-- A strictly positive centered defect gives a uniform relative Gram bound for all times. -/
theorem relative_gram_from_center (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (h0 : ∀ v, δ*(v ⬝ᵥ v) ≤ v ⬝ᵥ (centeredDefect τ c (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    ∃ β : ℝ, 0 < β ∧ ∀ t ≥ 0, ∀ v, β*(v ⬝ᵥ ((Matrix.of (M t)*Matrix.of (M t)) *ᵥ v)) ≤
      v ⬝ᵥ ((Matrix.of (W t)*(Matrix.of (W t))ᵀ) *ᵥ v) := by
  exact relative_gram_from_bounded_centers hτ hhalf hA sol hδ (B := c)
    (fun v => ⟨c,hc,le_rfl,h0 v⟩)

/-- Every uniformly positive relative Gram bound forces the sharp eventual feedback floor. -/
theorem tail_from_relative_gram (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {β : ℝ} (hβ : 0 < β)
    (hg : ∀ t ≥ 0, ∀ v, β*(v ⬝ᵥ ((Matrix.of (M t)*Matrix.of (M t)) *ᵥ v)) ≤
      v ⬝ᵥ ((Matrix.of (W t)*(Matrix.of (W t))ᵀ) *ᵥ v)) : TailFloor τ ℓ M := by
  obtain ⟨b,hb,hb0⟩ := HebbianEigenvolumePersistence.exists_positive_floor (sol 0 le_rfl).1
  let m := min b (ℓ*β)
  have hm : 0 < m := lt_min hb (mul_pos hℓ hβ)
  apply tail_from_recurrent_floor hτ hhalf hA sol hℓ hAlo hm
  intro t ht
  refine ⟨t,le_rfl,?_⟩
  intro v
  let J (u : ℝ) := Q v (feedbackDrive A (Matrix.of (W u)) (Matrix.of (M u)))
  let R (u : ℝ) := Q v (Matrix.of (M u))
  let f (u : ℝ) := Real.exp (u/τ)*(R u-m*(v ⬝ᵥ v))
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f
      (Real.exp (u/τ)*τ⁻¹*(J u-m*(v ⬝ᵥ v))) (Ici 0) u := by
    have hE := ((hasDerivWithinAt_id u (Ici 0)).div_const τ).exp
    apply (hE.mul ((feedback_deriv sol hu v).sub_const (m*(v ⬝ᵥ v)))).congr_deriv
    dsimp only [id_eq, J]; ring
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hmon : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
    intro u hu
    have hg' := input_gain_floor (sol u (interior_subset hu)).1 hℓ.le hAlo (hg u (interior_subset hu)) v
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right (min_le_right b (ℓ*β)) hn).trans hg'))
  have hh := hmon (a := 0) (b := t) (by simp) ht ht
  dsimp only [f] at hh
  simp only [zero_div, Real.exp_zero, one_mul] at hh
  have h0 : m*(v ⬝ᵥ v) ≤ R 0 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans (hb0 v)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr h0).trans hh) (Real.exp_pos _))

/-- A positive definite centered defect at initialization rules out boundary collapse,
including for anisotropic M and simple input spectrum, throughout the sharp timescale range. -/
theorem tail_from_positive_center (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {c : ℝ} (hc : 0 ≤ c)
    (hC : (centeredDefect τ c (Matrix.of (W 0)) (Matrix.of (M 0))).PosDef) : TailFloor τ ℓ M := by
  obtain ⟨δ,hδ,h0⟩ := HebbianEigenvolumePersistence.exists_positive_floor hC
  obtain ⟨β,hβ,hg⟩ := relative_gram_from_center hτ hhalf hA sol hc hδ h0
  exact tail_from_relative_gram hτ hhalf hA sol hℓ hAlo hβ hg

end HebbianCenteredCone
