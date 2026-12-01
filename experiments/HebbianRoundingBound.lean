import HebbianFrameCorrection
import HebbianSpectralRounding

/-! Linear control of the distance from an approximate reducing projection
to a true reducing projection, with repeated input eigenvalues allowed. -/
namespace HebbianRoundingBound

open Matrix HebbianSpectralRounding
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

private theorem sq_entries (X : Sq n) : ‖X‖^2 = ∑ i, ∑ j, (X i j)^2 := by
  rw [HebbianFrameCorrection.norm_sq_eq_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

theorem pinch_contraction (d : Fin n → ℝ) (T : Sq n) : ‖pinch d T‖ ≤ ‖T‖ := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (norm_nonneg _)
  rw [sq_entries,sq_entries]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : d i = d j <;> simp [pinch,h,sq_nonneg]

/-- A diagonal input has a uniform positive gap factor even for a repeated
or singleton spectrum. No lower bound on a selected eigenvalue is needed. -/
theorem diagonal_repair (d : Fin n → ℝ) :
    ∃ γ > 0, ∀ (T : Sq n), Tᵀ=T → T*T=T →
      ∃ J : Sq n, Jᵀ=J ∧ J*J=J ∧ diagonal d*J=J*diagonal d ∧
        γ*‖J-T‖ ≤ (3+4*‖T‖)*‖diagonal d*T-T*diagonal d‖ := by
  obtain ⟨γ,hγ,hg⟩ := frobenius_bound d
  refine ⟨γ,hγ,?_⟩
  intro T ht hi
  let H := pinch d T
  have hhs : Hᵀ=H := pinch_symmetric d T ht
  have hc : ‖H‖≤‖T‖ := pinch_contraction d T
  obtain ⟨J,hj,hjj,hA,he⟩ := exists_pinch_round_projection d T ht
  change ((J-H)*(J-H)).trace ≤ 4 * ((H-H*H)*(H-H*H)).trace at he
  have hjnorm : ‖J-H‖ ≤ 2*‖H-H*H‖ := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (by positivity)
    rw [mul_pow,HebbianFrameCorrection.norm_sq_eq_trace,HebbianFrameCorrection.norm_sq_eq_trace]
    simpa only [transpose_sub,transpose_mul,hhs,hj,show (2:ℝ)^2=4 by norm_num] using he
  have heq : H-H*H = (H-T)-(H-T)*H-T*(H-T) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub,hi]; abel
  have hdef : ‖H-H*H‖ ≤ (1+2*‖T‖)*‖H-T‖ := by
    have hl := (norm_sub_le (H-T) ((H-T)*H)).trans (add_le_add le_rfl
      (Matrix.frobenius_norm_mul (H-T) H))
    have hh := (norm_sub_le ((H-T)-(H-T)*H) (T*(H-T))).trans
      (add_le_add hl (Matrix.frobenius_norm_mul T (H-T)))
    rw [heq]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hc (norm_nonneg (H-T))]
  have tri : ‖J-T‖ ≤ ‖J-H‖+‖H-T‖ := by
    simpa only [dist_eq_norm] using dist_triangle J H T
  have hdist : ‖J-T‖ ≤ (3+4*‖T‖)*‖H-T‖ := by linarith only [tri,hjnorm,hdef]
  have hg' := hg T
  change γ*‖T-H‖ ≤ _ at hg'
  rw [norm_sub_rev T H] at hg'
  have hmono := mul_le_mul_of_nonneg_left hg' (show 0≤3+4*‖T‖ by positivity)
  refine ⟨J,hj,hjj,hA,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hdist hγ.le,hmono]

/-- The estimate in arbitrary input coordinates follows by orthogonal
conjugation. Its constant depends only on the fixed covariance spectrum. -/
theorem hermitian_repair (A : Sq n) (hA : A.IsHermitian) :
    ∃ γ > 0, ∀ (T : Sq n), Tᵀ=T → T*T=T →
      ∃ J : Sq n, Jᵀ=J ∧ J*J=J ∧ A*J=J*A ∧
        γ*‖J-T‖ ≤ (3+4*‖T‖)*‖A*T-T*A‖ := by
  let d := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  have ha : A=L (diagonal d) := by
    simpa only [L,U,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hA.spectral_theorem
  have htr (Z : Sq n) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  have hlt (Z : Sq n) : (L Z)ᵀ = L Zᵀ := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (map_star L Z).symm
  have hinorm (Z : Sq n) : ‖L Z‖=‖Z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [HebbianFrameCorrection.norm_sq_eq_trace,HebbianFrameCorrection.norm_sq_eq_trace,hlt,← map_mul,htr]
  obtain ⟨γ,hγ,hg⟩ := diagonal_repair d
  refine ⟨γ,hγ,?_⟩
  intro T hs hi
  let T₀ := L.symm T
  have ht : T = L T₀ := (L.apply_symm_apply T).symm
  have hst : T₀ᵀ=T₀ := L.injective (by change L (T₀ᵀ)=L T₀; rw [← hlt,← ht,hs])
  have hit : T₀*T₀=T₀ := L.injective (by change L (T₀*T₀)=L T₀; rw [map_mul,← ht,hi])
  obtain ⟨J,hj,hjj,hc,he⟩ := hg T₀ hst hit
  refine ⟨L J,by rw [hlt,hj],by rw [← map_mul,hjj],?_,?_⟩
  · rw [ha,← map_mul,← map_mul,hc]
  · rw [ha,ht,← map_sub,← map_mul,← map_mul,← map_sub,hinorm,hinorm,hinorm]
    exact he

/-- Repair an orthonormal frame whose reducing defect is small to a frame
defining an exact physical equilibrium. Its movement is linear in that defect. -/
theorem repair_normalized_frame {k : ℕ} (A : Sq n) (hA : A.PosDef) (τ : ℝ) :
    ∃ γ > 0, ∀ (U : Matrix (Fin k) (Fin n) ℝ), U*Uᵀ=1 →
      let T := Uᵀ*U
      let b := ‖U‖
      let d := ((3+4*‖T‖)*‖A*T-T*A‖)/γ
      b^2*d < 1 → (1+2*b*(b^2+b))*d < 1 →
      ∃ V : Matrix (Fin k) (Fin n) ℝ, V*Vᵀ=1 ∧ ‖V-U‖ ≤ (b^2+b)*d ∧
        let M := V*A*Vᵀ
        M.PosDef ∧ OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A (M*V) M=0 ∧
        OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A (M*V) M=0 := by
  obtain ⟨γ,hγ,hg⟩ := hermitian_repair A hA.isHermitian
  refine ⟨γ,hγ,?_⟩
  intro U hu T b d h1 h2
  have hT : Tᵀ=T := by simp only [T,transpose_mul,transpose_transpose]
  have hi : T*T=T := by
    change (Uᵀ*U)*(Uᵀ*U)=Uᵀ*U
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U Uᵀ U,hu,Matrix.one_mul]
  obtain ⟨J,hs,hj,hc,he⟩ := hg T hT hi
  have hd : ‖J-T‖ ≤ d := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm ‖J-T‖ γ] using he)
  have hb : 0 ≤ b := norm_nonneg U
  obtain ⟨V,hv,hjv,hm⟩ := HebbianFrameCorrection.lift_nearby_projection U hu J hs hj
    ((mul_le_mul_of_nonneg_left hd (sq_nonneg b)).trans_lt h1)
    ((mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+2*b*(b^2+b) by positivity)).trans_lt h2)
  refine ⟨V,hv,hm.trans (mul_le_mul_of_nonneg_left hd (add_nonneg (sq_nonneg _) hb)),?_⟩
  exact HebbianFrameCorrection.equilibrium_of_reducing_frame τ hA V hv (by simpa only [hjv] using hc)

#print axioms repair_normalized_frame
#print axioms hermitian_repair
#print axioms diagonal_repair

end HebbianRoundingBound
