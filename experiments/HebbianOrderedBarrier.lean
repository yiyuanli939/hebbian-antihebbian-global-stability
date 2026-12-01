import HebbianClosedPersistence

/-! Uniform Rayleigh estimates for the ordered-eigenvalue barriers. -/

namespace HebbianOrderedBarrier

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology
open HebbianEndpointComparison (feedbackDrive)

variable {k n : ℕ}

private theorem adjoint_pair (B : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ) (x : Fin n → ℝ) :
    v ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ v) ⬝ᵥ x := by
  rw [← Matrix.dotProduct_transpose_mulVec B, dotProduct_comm]

/-- The decaying signed defect gives a forcing inequality in every output direction,
retaining the exact penalty for that direction. -/
theorem physical_drive_lower {τ ℓ K t : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hℓ : 0 ≤ ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hinit : ∀ v, -K*(v ⬝ᵥ v) ≤ v ⬝ᵥ
      (HebbianGlobalBounds.defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v))
    (ht : 0 ≤ t) (v : Fin k → ℝ) :
    let Y := Matrix.of (M t)
    let w := Y⁻¹ *ᵥ v
    ℓ*(2*τ*(v ⬝ᵥ v) - (Real.exp (-4*t)*K)*(w ⬝ᵥ w)) ≤
      v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) Y *ᵥ v) := by
  let X := Matrix.of (W t)
  let Y := Matrix.of (M t)
  let w := Y⁻¹ *ᵥ v
  let x := Xᵀ *ᵥ w
  have hp : Y.PosDef := (sol t ht).1
  have hs := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
  have hi := (Matrix.isUnit_iff_isUnit_det Y).mp hp.isUnit
  have hsi := (Matrix.isHermitian_iff_isSymm.mp hp.inv.isHermitian).eq
  have hy : Y *ᵥ w = v := by rw [show w = Y⁻¹ *ᵥ v by rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y hi, Matrix.one_mulVec]
  have hsq : w ⬝ᵥ ((Y*Y) *ᵥ w) = v ⬝ᵥ v := by rw [← Matrix.mulVec_mulVec, adjoint_pair, hs, hy]
  have hxx : w ⬝ᵥ ((X*Xᵀ) *ᵥ w) = x ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec, adjoint_pair]
  have hd : v ⬝ᵥ (feedbackDrive A X Y *ᵥ v) = x ⬝ᵥ (A *ᵥ x) := by
    simp only [feedbackDrive, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, adjoint_pair Y⁻¹,
      hsi, adjoint_pair X, x, w]
  have hdft := HebbianClosedPersistence.defect_decay_floor hτ hhalf hA sol hinit ht w
  change _ ≤ w ⬝ᵥ ((X*Xᵀ - (2*τ) • (Y*Y)) *ᵥ w) at hdft
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hsq, hxx] at hdft
  change ℓ*(2*τ*(v ⬝ᵥ v)-(Real.exp (-4*t)*K)*(w ⬝ᵥ w)) ≤ v ⬝ᵥ (feedbackDrive A X Y *ᵥ v)
  rw [hd]
  exact (mul_le_mul_of_nonneg_left (by linarith : 2*τ*(v ⬝ᵥ v)-
    (Real.exp (-4*t)*K)*(w ⬝ᵥ w) ≤ x ⬝ᵥ x) hℓ).trans (hAlo x)

/-- Bounding every entry controls every Rayleigh quotient, also without symmetry. -/
theorem abs_quad_le (D : Matrix (Fin k) (Fin k) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ i j, |D i j| ≤ δ) (v : Fin k → ℝ) :
    |v ⬝ᵥ (D *ᵥ v)| ≤ (k:ℝ)*δ*(v ⬝ᵥ v) := by
  classical
  have term (i j) : |v i * (D i j * v j)| ≤ δ/2*(v i*v i+v j*v j) := by
    simp only [abs_mul]
    calc
      |v i| * (|D i j| * |v j|) ≤ |v i| * (δ * |v j|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD i j) (abs_nonneg _)) (abs_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg hδ (sq_nonneg (|v i|-|v j|)), sq_abs (v i), sq_abs (v j)]
  change |∑ i, v i * ∑ j, D i j * v j| ≤ _
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, |∑ j, v i * (D i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * (D i j * v j)| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, δ/2*(v i*v i+v j*v j) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      simp [dotProduct, ← Finset.mul_sum]
      ring

/-- A fixed subspace above the contact floor remains above it immediately to the
right when the entire subspace has strictly larger recurrent forcing. -/
theorem subspace_right_contact {τ b ρ t : ℝ} (hτ : 0 < τ) (hgap : b < ρ)
    {A : Matrix (Fin n) (Fin n) ℝ} {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (ht : 0 ≤ t) (V : Submodule ℝ (Fin k → ℝ))
    (hM : ∀ v ∈ V, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v))
    (hQ : ∀ v ∈ V, ρ*(v ⬝ᵥ v) ≤ v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v)) :
    ∀ᶠ s in 𝓝[>] t, ∀ v ∈ V, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M s) *ᵥ v) := by
  let Y := Matrix.of (M t)
  let Q := feedbackDrive A (Matrix.of (W t)) Y
  let J := rhsM τ A (Matrix.of (W t)) Y
  let δ := ((ρ-b)/τ)/((k:ℝ)+1)
  have hden : 0 < (k:ℝ)+1 := by positivity
  have hδ : 0 < δ := div_pos (div_pos (sub_pos.mpr hgap) hτ) hden
  have hδeq : ((k:ℝ)+1)*δ = (ρ-b)/τ := by dsimp [δ]; field_simp
  have hsl : Tendsto (slope M t) (𝓝[>] t) (𝓝 (Matrix.of.symm J)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp
      ((sol t ht).2.2.mono (fun s (hs : t < s) => ht.trans hs.le))
  have heps : ∀ᶠ s in 𝓝[>] t, ∀ i j, |slope M t s i j-J i j| ≤ δ := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hsl i) j
    filter_upwards [(Metric.tendsto_nhds.mp hij) δ hδ] with s hs
    change |slope M t s i j-J i j| < δ at hs
    exact hs.le
  have hnear : ∀ᶠ s in 𝓝[>] t, s < t+τ :=
    (eventually_lt_nhds (lt_add_of_pos_right t hτ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [heps,hnear,self_mem_nhdsWithin] with s hs hsτ hst
  have hpos : 0 < s-t := sub_pos.mpr hst
  have hcoe : 0 ≤ 1-(s-t)*τ⁻¹ := by
    rw [← div_eq_mul_inv, sub_nonneg, div_le_one hτ]
    linarith
  intro v hv
  let m := v ⬝ᵥ (Y *ᵥ v)
  let a := v ⬝ᵥ (Q *ᵥ v)
  let w := v ⬝ᵥ v
  have hw : 0 ≤ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hvM : b*w ≤ m := hM v hv
  have hvQ : ρ*w ≤ a := hQ v hv
  have hpert := abs_quad_le (Matrix.of (slope M t s) - J) hδ.le (hs · ·) v
  rw [Matrix.sub_mulVec, dotProduct_sub, abs_le] at hpert
  have hJ : v ⬝ᵥ (J *ᵥ v) = τ⁻¹*(a-m) := by
    change v ⬝ᵥ ((τ⁻¹ • (Q-Y)) *ᵥ v) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub]
    rfl
  rw [hJ] at hpert
  have ident : (s-t) • Matrix.of (slope M t s) + Y = Matrix.of (M s) := by
    exact congrArg Matrix.of (sub_smul_slope_vadd M t s)
  rw [← ident, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul]
  change b*w ≤ (s-t)*(v ⬝ᵥ (Matrix.of (slope M t s) *ᵥ v))+m
  have he : (k:ℝ)*δ ≤ τ⁻¹*(ρ-b) := by
    rw [← div_eq_inv_mul, ← hδeq]
    nlinarith
  have hfinal : b*w ≤ (1-(s-t)*τ⁻¹)*m+(s-t)*(τ⁻¹*a-(k:ℝ)*δ*w) := by
    have hgain := mul_le_mul_of_nonneg_left hvQ (mul_nonneg hpos.le (inv_nonneg.mpr hτ.le))
    have herr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hw) hpos.le
    nlinarith [mul_le_mul_of_nonneg_left hvM hcoe]
  have hl := mul_le_mul_of_nonneg_left hpert.1 hpos.le
  change (s-t)*-((k:ℝ)*δ*w) ≤ (s-t)*(_ - τ⁻¹*(a-m)) at hl
  linarith only [hfinal, hl]

/-- A constant barrier persists if every contact has points above it immediately to the right. -/
theorem protect_floor {m : ℝ → ℝ} {T a : ℝ} (hc : ContinuousOn m (Ici T))
    (hinit : a ≤ m T)
    (hcontact : ∀ t ≥ T, m t = a → ∀ᶠ s in 𝓝[>] t, a ≤ m s) :
    ∀ t ≥ T, a ≤ m t := by
  intro u hu
  have hclosed : IsClosed ({s | a ≤ m s} ∩ Icc T u) := by
    rw [inter_comm]
    exact (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  apply hclosed.Icc_subset_of_forall_exists_gt hinit _ ⟨hu,le_rfl⟩
  rintro t ⟨hmt,ht⟩ s hts
  change a ≤ m t at hmt
  have hnear : ∀ᶠ y in 𝓝[>] t, a ≤ m y := by
    rcases lt_or_eq_of_le hmt with h | h
    · have hn := (hc t ht.1).preimage_mem_nhdsWithin (Ioi_mem_nhds h)
      have hr : Ici T ∈ 𝓝[>] t := mem_of_superset self_mem_nhdsWithin (fun y hy => ht.1.trans hy.le)
      have hnear : ∀ᶠ y in 𝓝[>] t, a < m y := nhdsWithin_le_of_mem hr hn
      exact hnear.mono fun _ hya => hya.le
    · exact hcontact t ht.1 h.symm
  exact (hnear.and (Ioc_mem_nhdsGT hts)).exists

/-- For a nonnegative exponentially decreasing gate, protecting each sufficiently
small constant floor gives the alternative for each ordered eigenvalue. -/
theorem floor_or_small {m : ℝ → ℝ} {b κ : ℝ} (hb : 0 < b) (hκ : 0 < κ)
    (hc : ContinuousOn m (Ici 0))
    (hcontact : ∀ t ≥ 0, b*Real.exp (-2*t) ≤ m t → m t < κ →
      ∀ᶠ s in 𝓝[>] t, m t ≤ m s) :
    (∃ a > 0, ∀ᶠ t in atTop, a ≤ m t) ∨ (∀ᶠ t in atTop, m t ≤ b*Real.exp (-2*t)) := by
  have decay : Tendsto (fun t : ℝ => b*Real.exp (-2*t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))).const_mul b
  by_cases h : ∃ t ≥ 0, b*Real.exp (-2*t) < κ ∧ b*Real.exp (-2*t) < m t
  · obtain ⟨t,ht,htκ,htm⟩ := h
    let a := b*Real.exp (-2*t)
    have ha : 0 < a := mul_pos hb (Real.exp_pos _)
    refine Or.inl ⟨a,ha,eventually_atTop.2 ⟨t,protect_floor
      (hc.mono (Ici_subset_Ici.mpr ht)) htm.le ?_⟩⟩
    intro s hs hms
    have hgate : b*Real.exp (-2*s) ≤ a :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb.le
    simpa only [hms] using hcontact s (ht.trans hs) (hms ▸ hgate) (hms ▸ htκ)
  · right
    filter_upwards [decay.eventually_lt_const hκ, eventually_ge_atTop (0:ℝ)] with t ht hpos
    exact le_of_not_gt fun hgt => h ⟨t,hpos,ht,hgt⟩

#print axioms physical_drive_lower
#print axioms abs_quad_le
#print axioms floor_or_small

end HebbianOrderedBarrier
