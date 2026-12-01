import OMAStatements.S_aist_hebbian_antihebbian_global_stability

/-!
# Hebbian/anti-Hebbian global stability: persistence, interior convergence, saddle avoidance
Credit: @yiyuanli939

DRAFT, not submitted. This is `ClaudeHebbianEndgame.lean` in the shape the platform asks of
`reductions/aist-hebbian-antihebbian-global-stability.R1.lean`.

H1 (persistence): off a null set of initial data, the feedback matrix has an eventual uniform
positive floor.
H2 (interior convergence): every solution with such a floor converges to a single state with
positive definite feedback.
H3 (saddle avoidance): off a null set of initial data, a positive definite limit has its whole
feedback spectrum above the gap threshold.

The proof of the target from H1, H2, H3 shows that a limit is an equilibrium, that the filter
rows are orthonormal there, and that their span is the top eigenspace.
-/

namespace OMA.R_aist_hebbian_antihebbian_global_stability_R1

open Matrix Set Filter Topology MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability

def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
    ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
    ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
      IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
      ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, 0 ≤ T ∧
        ∀ t : ℝ, T ≤ t → (Matrix.of (M t) - ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef

def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
    IsSolution τ A W M →
    (∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ t : ℝ, T ≤ t → (Matrix.of (M t) - ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef) →
    ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
      Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧ (Matrix.of Mst).PosDef

def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
    ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
    ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
      IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
      ∀ Wst : Fin k → Fin n → ℝ, ∀ Mst : Fin k → Fin k → ℝ,
        Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) → (Matrix.of Mst).PosDef →
        (Matrix.of Mst - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef

/-- If a path on the closed half-line converges and its one-sided velocity converges, then the
limiting velocity is zero. -/
theorem velocity_limit_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a v : E}
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (g t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 v)) : v = 0 := by
  by_contra hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hg) (‖v‖ / 2) (by positivity)
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hf) 1 one_pos
  set T := max (max T₁ T₂) 0 with hTdef
  have hT0 : 0 ≤ T := le_max_right _ _
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hderiv : ∀ s ∈ Ici T, HasDerivWithinAt (fun s => f s - s • v) (g s - v) (Ici T) s := by
    intro s hs
    have h1 := (hd s (hT0.trans hs)).mono (Ici_subset_Ici.mpr hT0)
    have h2 : HasDerivWithinAt (fun s : ℝ => s • v) v (Ici T) s := by
      simpa using (hasDerivWithinAt_id s (Ici T)).smul_const v
    exact h1.sub h2
  have hbound : ∀ s ∈ Ici T, ‖g s - v‖ ≤ ‖v‖ / 2 := by
    intro s hs
    have h := hT₁ s (hTT₁.trans hs)
    rw [dist_eq_norm] at h
    exact h.le
  set K := ‖f T - a‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  set t := T + 2 * (K + 2) / ‖v‖ with ht
  have hgap : t - T = 2 * (K + 2) / ‖v‖ := by rw [ht]; ring
  have hgap0 : 0 ≤ t - T := by rw [hgap]; positivity
  have htT : T ≤ t := sub_nonneg.mp hgap0
  have hk : ‖(f t - t • v) - (f T - T • v)‖ ≤ ‖v‖ / 2 * ‖t - T‖ :=
    (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr htT)
  have hft : ‖f t - a‖ < 1 := by
    have h := hT₂ t (hTT₂.trans htT)
    rwa [dist_eq_norm] at h
  have e : (f t - t • v) - (f T - T • v) = (f t - f T) - (t - T) • v := by
    rw [sub_smul]; abel
  rw [e, Real.norm_eq_abs, abs_of_nonneg hgap0] at hk
  have h3 : ‖(t - T) • v‖ ≤ ‖f t - f T‖ + ‖(f t - f T) - (t - T) • v‖ := by
    have h := norm_sub_le (f t - f T) ((f t - f T) - (t - T) • v)
    rwa [sub_sub_cancel] at h
  have h4 : ‖(t - T) • v‖ = (t - T) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgap0]
  have h5 : ‖f t - f T‖ ≤ ‖f t - a‖ + ‖f T - a‖ := by
    have h := norm_sub_le (f t - a) (f T - a)
    rwa [sub_sub_sub_cancel_right] at h
  have h6 : (t - T) * ‖v‖ = 2 * (K + 2) := by
    rw [hgap]; field_simp
  have h7 : ‖v‖ / 2 * (t - T) = K + 2 := by linarith
  rw [h4] at h3
  linarith

/-- The official vector field is continuous at every state with positive definite feedback. -/
theorem continuousAt_rhs {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {z : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)} (hM : (Matrix.of z.2).PosDef) :
    ContinuousAt (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) =>
      ((Matrix.of.symm (rhsW A (Matrix.of p.1) (Matrix.of p.2)),
        Matrix.of.symm (rhsM τ A (Matrix.of p.1) (Matrix.of p.2))) :
        (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ))) z := by
  let N := Matrix (Fin k) (Fin k) ℝ
  let B := Matrix (Fin k) (Fin n) ℝ
  let S := (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)
  have hinv : ContinuousAt (Inv.inv : N → N) (Matrix.of z.2) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hM.det_pos.ne')
  have hI : ContinuousAt (fun p : S => (Matrix.of p.2)⁻¹) z :=
    hinv.comp (f := fun p : S => Matrix.of p.2)
      (show ContinuousAt (fun p : S => Matrix.of p.2) z from continuous_snd.continuousAt)
  let poly (p : (B × N) × N) : B × N :=
    ((2 : ℝ) • (p.2 * p.1.1 * A - p.1.1),
      τ⁻¹ • (p.2 * p.1.1 * A * p.1.1ᵀ * p.2 - p.1.2))
  have hw : Continuous (fun p : (B × N) × N => p.1.1) := continuous_fst.fst
  have hm : Continuous (fun p : (B × N) × N => p.1.2) := continuous_fst.snd
  have hj : Continuous (fun p : (B × N) × N => p.2) := continuous_snd
  have ha : Continuous (fun _ : (B × N) × N => A) := continuous_const
  have hc : Continuous poly := by
    have hfirst := (((hj.matrix_mul hw).matrix_mul ha).sub hw).const_smul (2 : ℝ)
    have hsecond := (((((hj.matrix_mul hw).matrix_mul ha).matrix_mul
      hw.matrix_transpose).matrix_mul hj).sub hm).const_smul (τ⁻¹)
    exact hfirst.prodMk hsecond
  let paired (p : S) : (B × N) × N :=
    ((Matrix.of p.1, Matrix.of p.2), (Matrix.of p.2)⁻¹)
  have hpair : ContinuousAt paired z := continuousAt_id.prodMk hI
  exact hc.continuousAt.comp (f := paired) hpair

/-- A limit of an official solution with positive definite limiting feedback is an
equilibrium of both equations. -/
theorem limit_is_equilibrium {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hlim : Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)))
    (hpd : (Matrix.of Mst).PosDef) :
    rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
      rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 := by
  have hd : ∀ t ≥ 0, HasDerivWithinAt (fun t => (W t, M t))
      ((Matrix.of.symm (rhsW A (Matrix.of (W t)) (Matrix.of (M t))),
        Matrix.of.symm (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)))) :
        (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)) (Ici 0) t :=
    fun t ht => (sol t ht).2.1.prodMk (sol t ht).2.2
  have hg := (continuousAt_rhs τ A (z := (Wst, Mst)) hpd).tendsto.comp hlim
  have h0 := velocity_limit_eq_zero hd hlim hg
  exact ⟨congrArg Matrix.of (congrArg Prod.fst h0), congrArg Matrix.of (congrArg Prod.snd h0)⟩

/-- Equilibrium algebra: the filter intertwines the input covariance with the feedback matrix
and has orthonormal rows. -/
theorem equilibrium_filter {k n : ℕ} {τ : ℝ} (hτ : τ ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (hW : rhsW A W M = 0) (hM0 : rhsM τ A W M = 0) :
    (M⁻¹ * W) * A = M * (M⁻¹ * W) ∧ (M⁻¹ * W) * (M⁻¹ * W)ᵀ = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hWA : M⁻¹ * W * A = W := by
    have h1 : M⁻¹ * W * A - W = 0 := by
      have h2 := congrArg ((2 : ℝ)⁻¹ • ·) hW
      simpa [rhsW, smul_smul] using h2
    exact sub_eq_zero.mp h1
  have hMA : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := by
    have h1 : M⁻¹ * W * A * Wᵀ * M⁻¹ - M = 0 := by
      have h2 := congrArg (τ • ·) hM0
      simpa [rhsM, smul_smul, mul_inv_cancel₀ hτ] using h2
    exact sub_eq_zero.mp h1
  have hWW : W * Wᵀ * M⁻¹ = M := by rwa [hWA] at hMA
  refine ⟨?_, ?_⟩
  · rw [hWA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
  · calc
      (M⁻¹ * W) * (M⁻¹ * W)ᵀ = M⁻¹ * (W * Wᵀ * M⁻¹) := by
        simp only [Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
      _ = M⁻¹ * M := by rw [hWW]
      _ = 1 := hMinvM

/-- If the filter intertwines two symmetric matrices and the feedback spectrum lies above `c`,
then every filter row lies in the sum of the eigenspaces of the input covariance above `c`. -/
theorem filter_rows_mem_topSpace {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {F : Matrix (Fin k) (Fin n) ℝ}
    (hFA : F * A = M * F) {c : ℝ}
    (hgap : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef) (i : Fin k) :
    F i ∈ topSpace A c := by
  classical
  have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM).eq
  set U : Matrix (Fin k) (Fin k) ℝ := (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  have hUU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hrow : ∀ j, (Uᵀ * F) j ∈ topSpace A c := by
    intro j
    set v : Fin k → ℝ := ⇑(hM.eigenvectorBasis j) with hv
    have hGj : (Uᵀ * F) j = v ᵥ* F := by
      rw [Matrix.mul_apply_eq_vecMul]
      rfl
    have hMv : M *ᵥ v = hM.eigenvalues j • v := hM.mulVec_eigenvectorBasis j
    rw [hGj]
    by_cases hz : v ᵥ* F = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hv0 : v ≠ 0 := by
      intro h
      exact hz (by rw [h, Matrix.zero_vecMul])
    have hlt : c < hM.eigenvalues j := by
      have hp := hgap.dotProduct_mulVec_pos hv0
      have hs : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun l _ => mul_self_nonneg (v l))
      have he : star v ⬝ᵥ ((M - c • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ v) =
          (hM.eigenvalues j - c) * (v ⬝ᵥ v) := by
        rw [star_trivial, Matrix.sub_mulVec, hMv, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← sub_smul, dotProduct_smul, smul_eq_mul]
      rw [he] at hp
      by_contra hle
      have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hle)) hs
      linarith
    have heig : v ᵥ* F ∈ Module.End.eigenspace (Matrix.toLin' A) (hM.eigenvalues j) := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      calc A *ᵥ (v ᵥ* F) = Aᵀ *ᵥ (v ᵥ* F) := by rw [hAT]
        _ = (v ᵥ* F) ᵥ* A := Matrix.mulVec_transpose A _
        _ = v ᵥ* (F * A) := Matrix.vecMul_vecMul _ _ _
        _ = v ᵥ* (M * F) := by rw [hFA]
        _ = (v ᵥ* M) ᵥ* F := (Matrix.vecMul_vecMul _ _ _).symm
        _ = (v ᵥ* Mᵀ) ᵥ* F := by rw [hMT]
        _ = (M *ᵥ v) ᵥ* F := by rw [Matrix.vecMul_transpose]
        _ = hM.eigenvalues j • (v ᵥ* F) := by rw [hMv, Matrix.smul_vecMul]
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hlt heig)
  have hF : F = U * (Uᵀ * F) := by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hsum : F i = ∑ j, U i j • (Uᵀ * F) j := by
    funext l
    refine (congrFun (congrFun hF i) l).trans ?_
    rw [Matrix.mul_apply, Finset.sum_apply]
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hrow j))

/-- With orthonormal rows and the right dimension, the row span is the top eigenspace. -/
theorem span_rows_eq_topSpace {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {F : Matrix (Fin k) (Fin n) ℝ}
    (hFA : F * A = M * F) (hFF : F * Fᵀ = 1) {c : ℝ}
    (hgap : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef)
    (hc : Module.finrank ℝ (topSpace A c) = k) :
    Submodule.span ℝ (Set.range fun i => F i) = topSpace A c := by
  have hle : Submodule.span ℝ (Set.range fun i => F i) ≤ topSpace A c :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact filter_rows_mem_topSpace hA hM hFA hgap i)
  have hli : LinearIndependent ℝ (fun i => F i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : g ᵥ* F = 0 := by
      rw [← hg]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    have h2 : g = 0 := by
      calc g = g ᵥ* (1 : Matrix (Fin k) (Fin k) ℝ) := (Matrix.vecMul_one g).symm
        _ = (g ᵥ* F) ᵥ* Fᵀ := by rw [Matrix.vecMul_vecMul, hFF]
        _ = 0 := by rw [h1, Matrix.zero_vecMul]
    exact congrFun h2 i
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => F i)) = k := by
    simpa using finrank_span_eq_card hli
  exact Submodule.eq_of_le_of_finrank_eq hle (hfr.trans hc.symm)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main := by
  intro h1 h2 h3 n k hk hkn A hA c hc τ hτ hτ2
  obtain ⟨Z₁, hZ₁, p⟩ := h1 n k hk hkn A hA c hc τ hτ hτ2
  obtain ⟨Z₂, hZ₂, s⟩ := h3 n k hk hkn A hA c hc τ hτ hτ2
  refine ⟨Z₁ ∪ Z₂, measure_union_null hZ₁ hZ₂, ?_⟩
  intro W₀ u hu hpd W M sol hW hM
  have hu₁ : (W₀, u) ∉ Z₁ := fun h => hu (Or.inl h)
  have hu₂ : (W₀, u) ∉ Z₂ := fun h => hu (Or.inr h)
  obtain ⟨Wst, Mst, hlim, hMst⟩ :=
    h2 n k hk hkn A hA c hc τ hτ hτ2 W M sol (p W₀ u hu₁ hpd W M sol hW hM)
  have hgap := s W₀ u hu₂ hpd W M sol hW hM Wst Mst hlim hMst
  obtain ⟨e1, e2⟩ := limit_is_equilibrium sol hlim hMst
  obtain ⟨hFA, hFF⟩ := equilibrium_filter hτ.ne' hMst e1 e2
  exact ⟨Wst, Mst, hlim, hMst, e1, e2, hFF,
    span_rows_eq_topSpace hA.isHermitian hMst.isHermitian hFA hFF hgap hc⟩

end OMA.R_aist_hebbian_antihebbian_global_stability_R1
