import HebbianEndpointCutoffInvariants

namespace HebbianEndpointCutoffBounds

open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat filterAt scaledField)
open scoped Matrix.Norms.Elementwise

variable {k n : ℕ}

/-- Each row of the filter is bounded using just the initial spectral floor
and an upper bound for the conserved Gram defect. -/
theorem filter_entry_bound {N : Mat k k} {R : Mat k n} {ε c : ℝ}
    (hN : N.PosDef) (hε : 0 < ε) (hc : 0 ≤ c)
    (hf : (N - ε • 1).PosSemidef)
    (hC : (c • 1 - (R*Rᵀ - N*N)).PosSemidef) (i : Fin k) (j : Fin n) :
    |(N⁻¹*R) i j| ≤ 2 + c / ε^2 := by
  let e : Fin k → ℝ := Pi.single i 1
  let u := N⁻¹ *ᵥ e
  have hNu : N *ᵥ u = e := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit), Matrix.one_mulVec]
  have heu : u ⬝ᵥ e = u i := dotProduct_single_one u i
  have hee : e ⬝ᵥ e = 1 := by rw [show e ⬝ᵥ e = e i from dotProduct_single_one e i]; simp [e]
  have hfloor : ε * (u ⬝ᵥ u) ≤ u i := by
    have h := hf.dotProduct_mulVec_nonneg u
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,hNu,heu,sub_nonneg] using h
  have hi : u i * u i ≤ u ⬝ᵥ u :=
    Finset.single_le_sum (fun l _ => mul_self_nonneg (u l)) (Finset.mem_univ i)
  have hinv : u ⬝ᵥ u ≤ 1 / ε^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hfloor hε.le,
      mul_le_mul_of_nonneg_left hi (sq_nonneg ε),sq_nonneg (ε*u i-1)]
  have hNT := (Matrix.isHermitian_iff_isSymm.mp hN.isHermitian).eq
  have hNTinv := (Matrix.isHermitian_iff_isSymm.mp hN.inv.isHermitian).eq
  have hNsq : u ⬝ᵥ ((N*N) *ᵥ u) = 1 := by
    rw [← Matrix.mulVec_mulVec,hNu,← Matrix.dotProduct_transpose_mulVec N e u,hNT,hNu,hee]
  let v := Rᵀ *ᵥ u
  have hRsq : u ⬝ᵥ ((R*Rᵀ) *ᵥ u) = v ⬝ᵥ v := by
    rw [← Matrix.mulVec_mulVec,← Matrix.dotProduct_transpose_mulVec R]
  have hsum : v ⬝ᵥ v ≤ 1 + c * (u ⬝ᵥ u) := by
    have h := hC.dotProduct_mulVec_nonneg u
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,hNsq,hRsq] at h
    linarith
  have hvj : v j = (N⁻¹*R) i j := by
    change (Rᵀ *ᵥ (N⁻¹ *ᵥ e)) j = _
    rw [Matrix.mulVec_mulVec, ← hNTinv, ← Matrix.transpose_mul]
    change (((N⁻¹ * R)ᵀ *ᵥ Pi.single i 1) j) = _
    rw [Matrix.mulVec_single_one,hNTinv]
    rfl
  have hj : v j * v j ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun l _ => mul_self_nonneg (v l)) (Finset.mem_univ j)
  rw [← hvj]
  have hb := mul_le_mul_of_nonneg_left hinv hc
  rw [mul_one_div] at hb
  nlinarith only [hsum,hb,hj,sq_nonneg (|v j|-1),abs_mul_abs_self (v j)]

private theorem mul_entry_bound {p q r : ℕ} (U : Mat p q) (V : Mat q r)
    {u v : ℝ} (hu : 0 ≤ u) (hU : ∀ i j, |U i j| ≤ u) (hV : ∀ i j, |V i j| ≤ v)
    (i j) : |(U*V) i j| ≤ q * (u*v) := by
  calc
    |(U*V) i j| ≤ ∑ l, |U i l * V l j| := by
      rw [Matrix.mul_apply]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin q, u*v := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hU i l) (hV l j) (abs_nonneg _) hu
    _ = _ := by simp

noncomputable def velocityBound (A : Mat n n) (ε c : ℝ) : ℝ :=
  let d := 2 + c / ε^2
  let p := (n : ℝ) * (d * ‖A‖)
  max p ((n : ℝ) * (p*d))

theorem field_bound {A : Mat n n} {z : State k n} {ε c : ℝ}
    (hN : (symOf z.2).PosDef) (hε : 0 < ε) (hc : 0 ≤ c)
    (hf : (symOf z.2 - ε • (1 : Mat k k)).PosSemidef)
    (hC : (c • (1 : Mat k k) - (Matrix.of z.1 * (Matrix.of z.1)ᵀ -
      symOf z.2 * symOf z.2)).PosSemidef) : ‖scaledField A z‖ ≤ velocityBound A ε c := by
  let d := 2 + c / ε^2
  let p := (n : ℝ) * (d * ‖A‖)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hb : 0 ≤ velocityBound A ε c := hp.trans (le_max_left _ _)
  let F := filterAt z
  have hF (i j) : |F i j| ≤ d := filter_entry_bound hN hε hc hf hC i j
  have hA (i j) : |A i j| ≤ ‖A‖ := by
    exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm (Matrix.of.symm A) i)
  have hP := mul_entry_bound F A hd hF hA
  have hQ := mul_entry_bound (F*A) Fᵀ hp hP (fun i j => hF j i)
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hb).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hb).mpr
    exact fun j => (hP i j).trans (le_max_left _ _)
  · apply (pi_norm_le_iff_of_nonneg hb).mpr
    exact fun ij => (hQ ij.1.1 ij.1.2).trans (le_max_right _ _)

theorem cutoff_bounds {A : Mat n n} {z : ℝ → State k n} {χ : ℝ → ℝ} {a b ε c : ℝ}
    (hA : A.PosSemidef) (h0 : (symOf (z a).2).PosDef) (hε : 0 < ε) (hc : 0 ≤ c)
    (hf : (symOf (z a).2 - ε • (1 : Mat k k)).PosSemidef)
    (hC : (c • (1 : Mat k k) - (Matrix.of (z a).1 * (Matrix.of (z a).1)ᵀ -
      symOf (z a).2 * symOf (z a).2)).PosSemidef)
    (hχ : ∀ t ∈ Icc a b, χ t ∈ Icc 0 1)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (χ t • scaledField A (z t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖χ t • scaledField A (z t)‖ ≤ velocityBound A ε c ∧
    ‖z t - z a‖ ≤ velocityBound A ε c * (t-a) := by
  have hvel (s) (hs : s ∈ Icc a b) : ‖χ s • scaledField A (z s)‖ ≤ velocityBound A ε c := by
    obtain ⟨hgain,hpos,hdef⟩ :=
      HebbianEndpointCutoffInvariants.packed_invariants hA h0 (fun t ht => (hχ t ht).1) hz hs
    have hfloor : (symOf (z s).2 - ε • (1 : Mat k k)).PosSemidef := by
      convert hgain.add hf using 1
      abel
    rw [← hdef] at hC
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ s hs).1]
    calc χ s * ‖scaledField A (z s)‖ ≤ 1 * ‖scaledField A (z s)‖ :=
          mul_le_mul_of_nonneg_right (hχ s hs).2 (norm_nonneg _)
      _ ≤ velocityBound A ε c := by simpa only [one_mul] using field_bound hpos hε hc hfloor hC
  have ha : a ∈ Icc a b := ⟨le_rfl,ht.1.trans ht.2⟩
  have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hz hvel ha ht
  exact ⟨hvel t ht,by simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] using hm⟩

/-- If the spatial cutoff is one on the tube dictated by the initial data and the
time horizon, the entire compactly supported trajectory solves the true equation. -/
theorem uncut_on_tube {A : Mat n n} {z : ℝ → State k n} {χ : State k n → ℝ}
    {a b ε c r : ℝ} {x : State k n}
    (hA : A.PosSemidef) (h0 : (symOf (z a).2).PosDef) (hε : 0 < ε) (hc : 0 ≤ c)
    (hf : (symOf (z a).2 - ε • (1 : Mat k k)).PosSemidef)
    (hC : (c • (1 : Mat k k) - (Matrix.of (z a).1 * (Matrix.of (z a).1)ᵀ -
      symOf (z a).2 * symOf (z a).2)).PosSemidef)
    (hx : dist (z a) x ≤ r) (hχ : ∀ y, χ y ∈ Icc 0 1)
    (hplateau : ∀ y, dist y x ≤ r + velocityBound A ε c * (b-a) →
      (symOf y.2 - ε • (1 : Mat k k)).PosSemidef → χ y = 1)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (χ (z t) • scaledField A (z t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (symOf (z t).2).PosDef ∧ HasDerivWithinAt z (scaledField A (z t)) (Icc a b) t := by
  obtain ⟨hgain,hpos,_⟩ :=
    HebbianEndpointCutoffInvariants.packed_invariants hA h0 (fun t _ => (hχ (z t)).1) hz ht
  have hb := (cutoff_bounds hA h0 hε hc hf hC (fun t _ => hχ (z t)) hz ht).2
  have hfloor : (symOf (z t).2 - ε • (1 : Mat k k)).PosSemidef := by
    convert hgain.add hf using 1
    abel
  have hL : 0 ≤ velocityBound A ε c := by
    apply le_trans _ (le_max_left _ _)
    change 0 ≤ (n : ℝ) * ((2+c/ε^2)*‖A‖)
    positivity
  have hs : dist (z t) x ≤ r + velocityBound A ε c * (b-a) := by
    have hdist := dist_triangle (z t) (z a) x
    rw [dist_eq_norm (z t) (z a)] at hdist
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hL]
  exact ⟨hpos,by simpa only [hplateau _ hs hfloor,one_smul] using hz t ht⟩

/-- Tube in the total state norm and all feedback quadratic forms. -/
theorem uncut_on_norm_floor {A : Mat n n} {z : ℝ → State k n} {χ : State k n → ℝ}
    {a b ε c r : ℝ}
    (hA : A.PosSemidef) (h0 : (symOf (z a).2).PosDef) (hε : 0 < ε) (hc : 0 ≤ c)
    (hf : (symOf (z a).2 - ε • (1 : Mat k k)).PosSemidef)
    (hC : (c • (1 : Mat k k) - (Matrix.of (z a).1 * (Matrix.of (z a).1)ᵀ -
      symOf (z a).2 * symOf (z a).2)).PosSemidef)
    (hx : ‖z a‖ ≤ r) (hχ : ∀ y, χ y ∈ Icc 0 1)
    (hplateau : ∀ y : State k n, ‖y‖ ≤ r + velocityBound A ε c * (b-a) →
      (∀ v : Fin k → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (symOf y.2 *ᵥ v)) → χ y = 1)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (χ (z t) • scaledField A (z t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (symOf (z t).2).PosDef ∧ HasDerivWithinAt z (scaledField A (z t)) (Icc a b) t := by
  apply uncut_on_tube hA h0 hε hc hf hC (x:=0) (r:=r) (by simpa using hx) hχ _ hz ht
  intro y hy hfloor
  apply hplateau y (by simpa using hy)
  intro v
  simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using hfloor.dotProduct_mulVec_nonneg v

end HebbianEndpointCutoffBounds
