import HebbianCone
import HebbianGlobalBounds

namespace HebbianEndpointComparison

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ}

private theorem sq_norm_nonneg (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem adjoint_pair (B : Matrix (Fin k) (Fin n) ℝ)
    (v : Fin k → ℝ) (x : Fin n → ℝ) :
    v ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ v) ⬝ᵥ x := by
  rw [← Matrix.dotProduct_transpose_mulVec B, dotProduct_comm]

private theorem square_floor {Y : Matrix (Fin k) (Fin k) ℝ} (hs : Yᵀ = Y)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v))
    (v : Fin k → ℝ) : c^2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Y*Y) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, adjoint_pair, hs]
  have h := sq_norm_nonneg (Y *ᵥ v - c • v)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (Y *ᵥ v) v] at h
  nlinarith [mul_le_mul_of_nonneg_left (hf v) hc]

variable {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- Recurrent forcing in the official feedback equation. -/
noncomputable def feedbackDrive (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) :=
  Y⁻¹ * X * A * Xᵀ * Y⁻¹

/-- An input spectral floor and a relative Gram floor bound the feedback forcing. -/
theorem input_gain_floor {X : Matrix (Fin k) (Fin n) ℝ} {Y : Matrix (Fin k) (Fin k) ℝ}
    (hY : Y.PosDef) {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ)
    (hA : ∀ x, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hgram : ∀ y, ρ * (y ⬝ᵥ ((Y*Y) *ᵥ y)) ≤ y ⬝ᵥ ((X*Xᵀ) *ᵥ y))
    (v : Fin k → ℝ) : (ℓ*ρ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (feedbackDrive A X Y *ᵥ v) := by
  let y := Y⁻¹ *ᵥ v
  let x := Xᵀ *ᵥ y
  have hs := (Matrix.isHermitian_iff_isSymm.mp hY.isHermitian).eq
  have hsi := (Matrix.isHermitian_iff_isSymm.mp hY.inv.isHermitian).eq
  have hi := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hy : Y *ᵥ y = v := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y hi, Matrix.one_mulVec]
  have hsq : y ⬝ᵥ ((Y*Y) *ᵥ y) = v ⬝ᵥ v := by rw [← Matrix.mulVec_mulVec, adjoint_pair, hs, hy]
  have hxx : y ⬝ᵥ ((X*Xᵀ) *ᵥ y) = x ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec, adjoint_pair]
  have hd : v ⬝ᵥ (feedbackDrive A X Y *ᵥ v) = x ⬝ᵥ (A *ᵥ x) := by
    simp only [feedbackDrive, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, adjoint_pair Y⁻¹,
      hsi, adjoint_pair X, x, y]
  rw [hd, mul_assoc]
  apply le_trans _ (hA x)
  apply mul_le_mul_of_nonneg_left _ hℓ
  simpa only [hsq, hxx] using hgram y

/-- At the endpoint the signed quadratic defect obeys an exact scalar decay law. -/
theorem half_defect_ray (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (v : Fin k → ℝ) :
    v ⬝ᵥ (HebbianGlobalBounds.defect (1/2) (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) =
      Real.exp (-2*t)^2 *
      (v ⬝ᵥ (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) := by
  have he := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => v ⬝ᵥ (X *ᵥ v))
    (HebbianCone.half_defect_exact hA sol ht)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at he
  change _ = Real.exp (-2*t)^2 * (v ⬝ᵥ (HebbianCone.defect _ _ _ *ᵥ v))
  rw [← he, ← mul_assoc, pow_two, ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp [HebbianGlobalBounds.defect, HebbianCone.defect]

private theorem gram_loss (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {q : ℝ} (h0 : ∀ y, -q * (y ⬝ᵥ y) ≤ y ⬝ᵥ
      (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ y))
    {t : ℝ} (ht : 0 ≤ t) (y : Fin k → ℝ) :
    y ⬝ᵥ ((Matrix.of (M t)*Matrix.of (M t)) *ᵥ y) -
      (q*Real.exp (-2*t)^2)*(y ⬝ᵥ y) ≤ y ⬝ᵥ ((Matrix.of (W t)*(Matrix.of (W t))ᵀ) *ᵥ y) := by
  have h := (mul_le_mul_of_nonneg_left (h0 y) (sq_nonneg (Real.exp (-2*t)))).trans
    (half_defect_ray sol hA ht y).symm.le
  norm_num [HebbianGlobalBounds.defect, Matrix.sub_mulVec, dotProduct_sub] at h
  simp only [neg_mul] at *
  linarith

/-- Quadratic Rayleigh quotients can be compared against any scalar subsolution
whose forcing lies below the true recurrent forcing on the whole forward ray. -/
private theorem compare (sol : IsSolution (1/2) A W M) (v : Fin k → ℝ)
    {f g : ℝ → ℝ} (h0 : f 0 ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (2*(g t - f t)) (Ici 0) t)
    (hg : ∀ t, 0 ≤ t → g t ≤ v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v))
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let Q (u : ℝ) := v ⬝ᵥ (Matrix.of (M u) *ᵥ v)
  let J (u : ℝ) := v ⬝ᵥ (feedbackDrive A (Matrix.of (W u)) (Matrix.of (M u)) *ᵥ v)
  have hQ (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt Q (2*(J u-Q u)) (Ici 0) u := by
    have hh : HasDerivWithinAt Q (v ⬝ᵥ (rhsM (1/2) A (Matrix.of (W u)) (Matrix.of (M u)) *ᵥ v)) (Ici 0) u := by
      unfold Q Matrix.mulVec dotProduct
      apply HasDerivWithinAt.fun_sum
      intro i _
      apply HasDerivWithinAt.const_mul
      apply HasDerivWithinAt.fun_sum
      intro j _
      exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol u hu).2.2 i) j).mul_const (v j)
    apply hh.congr_deriv
    norm_num [rhsM, J, feedbackDrive, Q, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub]
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt (fun s => Real.exp (2*s) * (Q s-f s))
      (2*Real.exp (2*u)*(J u-g u)) (Ici 0) u := by
    have he := ((hasDerivWithinAt_id u (Ici 0)).const_mul (2:ℝ)).exp
    apply (he.mul ((hQ u hu).sub (hf u hu))).congr_deriv
    simp only [id_eq, Pi.sub_apply]
    ring
  have hm : MonotoneOn (fun u => Real.exp (2*u) * (Q u-f u)) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
    intro u hu
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hg u (interior_subset hu)))
  have hh := hm (a := 0) (b := t) (by simp) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr h0).trans hh) (Real.exp_pos _))

/-- The coefficients solve the scalar equation with forcing a - d exp(-4t). -/
private theorem decaying_forcing (sol : IsSolution (1/2) A W M) (v : Fin k → ℝ)
    {a b d : ℝ} (h0 : b * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hg : ∀ t, 0 ≤ t → (a - d * Real.exp (-2*t)^2) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v))
    {t : ℝ} (ht : 0 ≤ t) :
    (a + (b-a-d)*Real.exp (-2*t) + d*Real.exp (-2*t)^2) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let z (u : ℝ) := Real.exp (-2*u)
  let f (u : ℝ) := (a + (b-a-d)*z u + d*(z u)^2) * (v ⬝ᵥ v)
  apply compare sol v (f := f) (g := fun u => (a-d*(z u)^2)*(v ⬝ᵥ v)) _ _ hg ht
  · simpa [f, z, show a+(b-a-d)+d=b by ring] using h0
  · intro u hu
    have hz : HasDerivWithinAt z (-2 * z u) (Ici 0) u := by
      apply (((hasDerivWithinAt_id u (Ici 0)).const_mul (-2:ℝ)).exp).congr_deriv
      dsimp [z]
      ring
    have h := ((((hz.const_mul (b-a-d)).const_add a).add ((hz.pow 2).const_mul d)).mul_const (v ⬝ᵥ v))
    apply h.congr_deriv
    simp only [f]
    ring

/-- Turn a lower bound for the feedback matrix into a relative Gram bound. -/
private theorem relative_gram (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {q θ c t : ℝ} (hC : ∀ y, -q*(y ⬝ᵥ y) ≤ y ⬝ᵥ
      (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ y))
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hm : ∀ y, c*(y ⬝ᵥ y) ≤ y ⬝ᵥ (Matrix.of (M t) *ᵥ y))
    (hscale : θ*c^2 = q*Real.exp (-2*t)^2) (y : Fin k → ℝ) :
    (1-θ)*(y ⬝ᵥ ((Matrix.of (M t)*Matrix.of (M t)) *ᵥ y)) ≤
      y ⬝ᵥ ((Matrix.of (W t)*(Matrix.of (W t))ᵀ) *ᵥ y) := by
  have hs := (Matrix.isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq
  have hsq := mul_le_mul_of_nonneg_left (square_floor hs hc hm y) hθ
  rw [← mul_assoc, hscale] at hsq
  linarith [gram_loss sol hA hC ht y]

/-- If M starts above bI and the Gram defect is bounded below by -qI with
q strictly below b², the endpoint attains the sharp lower envelope after a finite delay. -/
theorem endpoint_after_return (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {ℓ b q : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) (hq : 0 ≤ q) (hqb : q < b^2)
    (hfloor : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hM0 : ∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hC0 : ∀ v, -q*(v ⬝ᵥ v) ≤ v ⬝ᵥ
      (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ v : Fin k → ℝ,
      ℓ*(1-Real.exp (-2*(t-T)))*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let z (t : ℝ) := Real.exp (-2*t)
  let p := q/b^2
  have hp : 0 ≤ p := div_nonneg hq (sq_nonneg b)
  have hpb : p*b^2 = q := div_mul_cancel₀ _ (sq_pos_of_pos hb).ne'
  have hp1 : p < 1 := (div_lt_iff₀ (sq_pos_of_pos hb)).mpr (by simpa using hqb)
  let a := ℓ*(1-p)
  let h := min b a
  have hh : 0 < h := lt_min hb (mul_pos hℓ (sub_pos.mpr hp1))
  have hm (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      (z t*b)*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
    have hx := HebbianGlobalBounds.M_exp_lower_bound (by norm_num : (0:ℝ) < 1/2) hA sol v ht
    simp only [star_trivial] at hx
    have he : -t / (1/2:ℝ) = -2*t := by ring
    rw [he] at hx
    exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left (hM0 v) (Real.exp_pos _).le).trans hx)
  have first (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      a*(v ⬝ᵥ v) ≤ v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
    apply input_gain_floor (sol t ht).1 hℓ.le hfloor _ v
    apply relative_gram sol hA hC0 ht (mul_nonneg (Real.exp_pos _).le hb.le) hp (hm t ht)
    calc p*(z t*b)^2 = p*b^2*(z t)^2 := by ring
         _ = _ := by rw [hpb]
  have tail (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      h*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
    have hx := decaying_forcing sol v (a := a) (d := 0) (hM0 v)
      (fun u hu => by simpa using first u hu v) ht
    have hz1 : z t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hb1 := mul_nonneg (sub_nonneg.mpr (show h ≤ b from min_le_left _ _)) (Real.exp_pos (-2*t)).le
    have hℓ1 := mul_nonneg (sub_nonneg.mpr (show h ≤ a from min_le_right _ _)) (sub_nonneg.mpr hz1)
    have lower : h ≤ a + (b-a)*Real.exp (-2*t) := by dsimp [z] at hℓ1; nlinarith
    exact (mul_le_mul_of_nonneg_right lower (sq_norm_nonneg v)).trans (by simpa using hx)
  let r := q/h^2
  have hr : 0 ≤ r := div_nonneg hq (sq_nonneg _)
  have hrh : r*h^2 = q := div_mul_cancel₀ _ (sq_pos_of_pos hh).ne'
  have second (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      (ℓ - (ℓ*r)*Real.exp (-2*t)^2)*(v ⬝ᵥ v) ≤
        v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
    rw [show ℓ - (ℓ*r)*Real.exp (-2*t)^2 = ℓ*(1-r*z t^2) by dsimp [z]; ring]
    apply input_gain_floor (sol t ht).1 hℓ.le hfloor _ v
    apply relative_gram sol hA hC0 ht hh.le (mul_nonneg hr (sq_nonneg (z t))) (tail t ht)
    calc (r*z t^2)*h^2 = r*h^2*z t^2 := by ring
         _ = _ := by rw [hrh]
  let T := Real.log (1+r)/2
  have hT : 0 ≤ T := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  refine ⟨T,hT,?_⟩
  intro t ht v
  have hx := decaying_forcing sol v (a := ℓ) (d := ℓ*r) (hM0 v) (fun u hu => second u hu v) (hT.trans ht)
  have he : Real.exp (-2*(t-T)) = Real.exp (-2*t)*(1+r) := by
    rw [show -2*(t-T) = -2*t + Real.log (1+r) by dsimp [T]; ring,
      Real.exp_add, Real.exp_log (by linarith)]
  rw [he]
  apply le_trans _ hx
  apply mul_le_mul_of_nonneg_right _ (sq_norm_nonneg v)
  nlinarith [mul_nonneg hb.le (Real.exp_pos (-2*t)).le, mul_nonneg (mul_nonneg hℓ.le hr) (sq_nonneg (Real.exp (-2*t)))]

end HebbianEndpointComparison
