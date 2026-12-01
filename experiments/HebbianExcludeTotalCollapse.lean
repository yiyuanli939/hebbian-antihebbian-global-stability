import HebbianOrderedContinuity
import HebbianSpectralPeeling
import CodexHebbianUniformBounds

/-! Nonzero initial weights rule out the zero limiting feedback rank. -/
namespace HebbianExcludeTotalCollapse

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianOrderedContinuity HebbianOrderedMinmax
open scoped Topology MatrixOrder

variable {k n : ℕ}

private theorem ordered_cap {M : Matrix (Fin k) (Fin k) ℝ} (hp : M.PosDef) (hk : 0 < k)
    {b : ℝ} (hb : ordered hp.isHermitian ⟨0,hk⟩ ≤ b) : (b • 1 - M).PosSemidef := by
  let h := hp.isHermitian
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have he : M=U D := h.spectral_theorem
  have hb' (i : Fin k) : h.eigenvalues i ≤ b := by
    apply le_trans _ hb
    apply h.eigenvalues₀_antitone
    change 0 ≤ _
    exact Nat.zero_le _
  have hd : (b • 1-D).PosSemidef := by
    have hbdiag : b • (1 : Matrix (Fin k) (Fin k) ℝ)=Matrix.diagonal (fun _ => b) := by
      ext i j
      by_cases hij : i=j <;> simp [hij,Matrix.diagonal]
    rw [hbdiag,show D=Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) from rfl,
      Matrix.diagonal_sub,Matrix.posSemidef_diagonal_iff]
    exact fun j => sub_nonneg.mpr (hb' j)
  have hmap : U (b • 1-D)=b • 1-M := by rw [map_sub,map_smul,map_one,← he]
  rw [← hmap]
  exact hd.mul_mul_conjTranspose_same _

private theorem inverse_lower {M : Matrix (Fin k) (Fin k) ℝ} (hp : M.PosDef)
    {b : ℝ} (h : (b • 1-M).PosSemidef) : (b • M⁻¹-1).PosSemidef := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit
  have hcomm : Commute M⁻¹ (b • 1-M) := by
    show M⁻¹*(b • 1-M)=(b • 1-M)*M⁻¹
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul,Matrix.nonsing_inv_mul M hdet,Matrix.mul_nonsing_inv M hdet]
  have hh := Commute.mul_nonneg hp.inv.posSemidef.nonneg h.nonneg hcomm
  simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.nonsing_inv_mul M hdet] using hh.posSemidef

private theorem bounded_response {W : Matrix (Fin k) (Fin n) ℝ} (x : Fin n → ℝ) :
    ∑ i, (W*ᵥx) i ^2 ≤ (W*Wᵀ).trace * ∑ j, x j^2 := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,← pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change (∑ j, W i j*x j)^2 ≤ ∑ j, W i j^2*∑ l, x l^2
  rw [← Finset.sum_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W i) x

private theorem weighted_monotone {f g : ℝ → ℝ} {T a : ℝ}
    (hd : ∀ t ≥ T, HasDerivWithinAt f (g t) (Ici T) t)
    (hlo : ∀ t ≥ T, a*f t ≤ g t) :
    MonotoneOn (fun t => Real.exp (-a*t)*f t) (Ici T) := by
  have he (t : ℝ) (ht : T ≤ t) : HasDerivWithinAt (fun s => Real.exp (-a*s)*f s)
      (Real.exp (-a*t)*(g t-a*f t)) (Ici T) t := by
    have hx := ((hasDerivWithinAt_id t (Ici T)).const_mul (-a)).exp
    apply (hx.mul (hd t ht)).congr_deriv
    simp only [id_eq]; ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
    (fun t ht => (he t ht).continuousWithinAt) (fun t ht => (he t (interior_subset ht)).mono interior_subset)
  intro t ht
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hlo t (interior_subset ht)))

/-- Complete collapse contradicts growth of an initially nonzero response
column selected from an eigenbasis of A. The only boundedness input is the
already verified global width-independent weight-trace estimate. -/
theorem not_tendsto_top_zero {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hk : 0 < k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hn : Matrix.of (W 0) ≠ 0) :
    ¬ Tendsto (physicalOrdered sol ⟨0,hk⟩) atTop (𝓝 0) := by
  intro hlim
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  have hncol : ∃ j, Matrix.of (W 0)*ᵥ U.col j ≠ 0 := by
    by_contra! ha
    have hz : Matrix.of (W 0)*U=0 := by
      ext i j
      exact congrFun (ha j) i
    have hz' := congrArg (fun C : Matrix (Fin k) (Fin n) ℝ => C*star U) hz
    apply hn
    simpa only [Matrix.mul_assoc,show U*star U=1 from Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary,
      Matrix.mul_one,Matrix.zero_mul] using hz'
  obtain ⟨j,hj⟩ := hncol
  let x := U.col j
  let μ := hA.isHermitian.eigenvalues j
  have hμ : 0 < μ := hA.eigenvalues_pos j
  have hAx : A*ᵥx=μ • x := hA.isHermitian.mulVec_eigenvectorBasis j
  let v t := Matrix.of (W t)*ᵥx
  let b t := ∑ i, v t i ^ 2
  let g t := -4*((v t) ⬝ᵥ ((1-μ • (Matrix.of (M t))⁻¹)*ᵥv t))
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt b (g t) (Ici 0) t :=
    HebbianSpectralPeeling.response_energy_deriv sol hAx ht
  have hbsq (t : ℝ) : v t ⬝ᵥ v t=b t := by simp only [b,dotProduct,pow_two]
  have hnorm (t : ℝ) : 0 ≤ b t := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv0 : 0 < b 0 := by
    apply lt_of_le_of_ne (hnorm 0)
    intro hf
    apply hj
    apply dotProduct_self_eq_zero.mp
    exact (hbsq 0).trans hf.symm
  have hge (t : ℝ) (ht : 0 ≤ t) : (-4)*b t ≤ g t := by
    have hq := (sol t ht).1.inv.posSemidef.dotProduct_mulVec_nonneg (v t)
    simp only [star_trivial] at hq
    dsimp only [g]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,hbsq]
    nlinarith only [mul_nonneg hμ.le hq]
  have hpositive (t : ℝ) (ht : 0 ≤ t) : 0 < b t := by
    have hmon₀ := weighted_monotone hd hge
    have hh := hmon₀ (a:=0) (b:=t) (by simp) ht ht
    simp only [mul_zero,Real.exp_zero,one_mul] at hh
    exact pos_of_mul_pos_right (hv0.trans_le hh) (Real.exp_pos _).le
  have hev : ∀ᶠ t in atTop, physicalOrdered sol ⟨0,hk⟩ t < μ/2 :=
    hlim.eventually_lt_const (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (0:ℝ)))
  have hT0 := (hT T le_rfl).2
  have hlarge (t : ℝ) (ht : T ≤ t) : 4*b t ≤ g t := by
    have h := hT t ht
    rw [physicalOrdered_of_nonneg sol _ h.2] at h
    have cap := ordered_cap (sol t h.2).1 hk h.1.le
    have hin := (inverse_lower (sol t h.2).1 cap).dotProduct_mulVec_nonneg (v t)
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,hbsq] at hin
    dsimp only [g]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,hbsq]
    nlinarith only [hin]
  have hmon := weighted_monotone (fun t ht => (hd t (hT0.trans ht)).mono (Ici_subset_Ici.mpr hT0)) hlarge
  obtain ⟨C,_,hC⟩ := CodexHebbianUniformBounds.uniform_trace_bounds hτ hhalf hA sol
  let K := C*∑ l, x l^2
  have hup (t : ℝ) (ht : T ≤ t) : b t ≤ K := (bounded_response x).trans
    (mul_le_mul_of_nonneg_right (hC t (hT0.trans ht)).1 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hlim' : Tendsto (fun t : ℝ => Real.exp (-(4:ℝ)*t)*K) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<4))
    simpa [Function.comp_def,neg_mul] using he.mul_const K
  have hle : Real.exp (-(4:ℝ)*T)*b T ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
    (eventually_atTop.mpr ⟨T,fun t ht => (hmon (a:=T) (b:=t) (Set.mem_Ici.mpr le_rfl) ht ht).trans
      (mul_le_mul_of_nonneg_left (hup t ht) (Real.exp_pos _).le)⟩)
  exact (not_lt_of_ge hle) (mul_pos (Real.exp_pos _) (hpositive T hT0))

#print axioms not_tendsto_top_zero

end HebbianExcludeTotalCollapse
