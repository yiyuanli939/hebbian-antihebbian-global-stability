import HebbianFrameResidual
import HebbianRoundingBound

/-! A uniform linear error bound from the full Hebbian velocity to the exact
physical equilibrium set on each bounded positive-definite block. -/

namespace HebbianCompactRepair

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius

variable {k n : ℕ}

private theorem orthonormal_norm {U : Matrix (Fin k) (Fin n) ℝ} (hu : U*Uᵀ=1) :
    ‖U‖ = Real.sqrt (k : ℝ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [HebbianFrameCorrection.norm_sq_eq_trace,hu,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

/-- Every state with small velocity and bounded weights, feedback and inverse
feedback is linearly close to an exact equilibrium. All constants are uniform
on the indicated block, with no assumption on the multiplicities. -/
theorem nearby_equilibrium (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (τ : ℝ) (hτ : τ ≠ 0) (B : ℝ) (hB : 0 < B) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ),
      M.PosDef → ‖M‖ ≤ B → ‖M⁻¹‖ ≤ B → ‖W‖ ≤ B →
      let s := ‖rhsM τ A W M‖+‖rhsW A W M‖
      s < ε → ∃ (W₀ : Matrix (Fin k) (Fin n) ℝ) (M₀ : Matrix (Fin k) (Fin k) ℝ),
        M₀.PosDef ∧ rhsW A W₀ M₀=0 ∧ rhsM τ A W₀ M₀=0 ∧
          ‖M-M₀‖+‖W-W₀‖ ≤ C*s := by
  obtain ⟨γ,hγ,hrep⟩ := HebbianRoundingBound.repair_normalized_frame (k:=k) A hA τ
  let u := Real.sqrt (k:ℝ)
  let g := B^2*(|τ| * B + (1/2:ℝ)*B)
  let m := 2*u*((1/2:ℝ)+(‖A‖+B)*g)
  let d := (3+4*u^2)*m/γ
  let v := g+(u^2+u)*d
  let e := B^2
  let j := B*g + (1/2:ℝ)*e + (e+u)*‖A‖*v
  let L := 1+g+u^2*d+(1+2*u*(u^2+u))*d
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hg₀ : 0 ≤ g := by dsimp [g]; positivity
  have hm₀ : 0 ≤ m := by dsimp [m]; positivity
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hv₀ : 0 ≤ v := by dsimp [v]; positivity
  have he₀ : 0 ≤ e := sq_nonneg _
  have hj₀ : 0 ≤ j := by dsimp [j]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨1/L,by positivity,1+j+B*v+j*u,by positivity,?_⟩
  intro W M hp hMb hIb hWb s hs
  let P := rhsW A W M
  let Q := rhsM τ A W M
  let E := M⁻¹*W
  change ‖Q‖+‖P‖ < 1/L at hs
  have hs₀ : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsP : ‖P‖ ≤ s := by change _ ≤ ‖Q‖ + ‖P‖; linarith [norm_nonneg Q]
  have hsQ : ‖Q‖ ≤ s := by change _ ≤ ‖Q‖ + ‖P‖; linarith [norm_nonneg P]
  have hsL : L*s < 1 := by simpa only [mul_comm L] using (lt_div_iff₀ hL).mp hs
  have hsmall {a : ℝ} (ha : a ≤ L) : a*s < 1 :=
    (mul_le_mul_of_nonneg_right ha hs₀).trans_lt hsL
  let G := ‖M⁻¹‖^2*(|τ| * ‖M‖*‖Q‖+(1/2:ℝ)*‖W‖*‖P‖)
  have hG : G ≤ g*s := by
    calc G ≤ B^2*(|τ| * B*s+(1/2:ℝ)*B*s) := by dsimp only [G]; gcongr
         _ = g*s := by dsimp [g]; ring
  have hterm₁ : 0 ≤ u^2*d := by positivity
  have hterm₂ : 0 ≤ (1+2*u*(u^2+u))*d := by positivity
  have h1 : g*s < 1 := hsmall (by dsimp [L]; linarith only [hterm₁,hterm₂])
  obtain ⟨U,ho,hUE,hcomm⟩ := HebbianFrameResidual.normalized_physical_frame
    (W:=W) hτ hp (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq (hG.trans_lt h1)
  change ‖U-E‖ ≤ G at hUE
  let T := Uᵀ*U
  have hUn : ‖U‖=u := orthonormal_norm ho
  have hT : ‖T‖ ≤ u^2 := by
    simpa only [T,Matrix.frobenius_norm_transpose,hUn,pow_two] using Matrix.frobenius_norm_mul Uᵀ U
  have hc : ‖A*T-T*A‖ ≤ m*s := by
    change ‖A*T-T*A‖ ≤ 2*‖U‖*((1/2:ℝ)*‖P‖+(‖A‖+‖M‖)*G) at hcomm
    rw [hUn] at hcomm
    apply hcomm.trans
    calc 2*u*((1/2:ℝ)*‖P‖+(‖A‖+‖M‖)*G) ≤ 2*u*((1/2:ℝ)*s+(‖A‖+B)*(g*s)) := by
            dsimp only [G] at hG ⊢
            gcongr
         _ = m*s := by dsimp [m]; ring
  let D := ((3+4*‖T‖)*‖A*T-T*A‖)/γ
  have hD : D ≤ d*s := by
    calc D ≤ (3+4*u^2)*(m*s)/γ := by dsimp only [D]; gcongr
         _ = d*s := by dsimp [d]; ring
  have hd1 : u^2*D < 1 := by
    calc u^2*D ≤ (u^2*d)*s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
         _ < 1 := hsmall (by dsimp [L]; linarith only [hg₀,hterm₂])
  have hd2 : (1+2*u*(u^2+u))*D < 1 := by
    calc (1+2*u*(u^2+u))*D ≤ (1+2*u*(u^2+u))*(d*s) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
         _ = ((1+2*u*(u^2+u))*d)*s := (mul_assoc _ _ _).symm
         _ < 1 := hsmall (by dsimp [L]; linarith only [hg₀,hterm₁])
  have hh := hrep U ho
  change ‖U‖^2*D < 1 → (1+2*‖U‖*(‖U‖^2+‖U‖))*D < 1 → _ at hh
  obtain ⟨V,hV,hVU,hm0,hw0,hq0⟩ := hh (hUn ▸ hd1) (hUn ▸ hd2)
  let M₀ := V*A*Vᵀ
  have hVn : ‖V‖=u := orthonormal_norm hV
  have hEV : ‖E-V‖ ≤ v*s := by
    have htriangle : ‖E-V‖ ≤ ‖U-E‖ + ‖V-U‖ := by
      simpa only [dist_eq_norm,norm_sub_rev E U,norm_sub_rev U V] using dist_triangle E U V
    change ‖V-U‖ ≤ (‖U‖^2+‖U‖)*D at hVU
    rw [hUn] at hVU
    have hh' := htriangle.trans (add_le_add (hUE.trans hG)
      (hVU.trans (mul_le_mul_of_nonneg_left hD (by positivity))))
    exact hh'.trans_eq (by change g*s+(u^2+u)*(d*s) = (g+(u^2+u)*d)*s; ring)
  have hE : ‖E‖ ≤ e := by
    simpa only [e,pow_two] using (Matrix.frobenius_norm_mul M⁻¹ W).trans
      (mul_le_mul hIb hWb (norm_nonneg _) hB.le)
  have hgram : ‖E*Eᵀ-1‖ ≤ g*s := (HebbianFrameResidual.filter_gram_error hp).trans
    ((mul_le_mul_of_nonneg_left (HebbianFrameResidual.defect_le_velocity hτ hp)
      (sq_nonneg _)).trans hG)
  have hF : ‖E*A-M*E‖ ≤ (1/2:ℝ)*s := by
    change ‖(M⁻¹*W)*A-M*(M⁻¹*W)‖ ≤ _
    rw [HebbianFrameResidual.filter_intertwining hp,norm_smul]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] using
      (mul_le_mul_of_nonneg_left hsP (by norm_num : (0:ℝ) ≤ 1/2))
  have hdist := HebbianFrameCorrection.physical_distance_bounds E V M A
  have hM0 : ‖M-M₀‖ ≤ j*s := by
    apply hdist.1.trans
    rw [hVn]
    calc _ ≤ B*(g*s) + ((1/2:ℝ)*s)*e + (e+u)*‖A‖*(v*s) := by gcongr
         _ = j*s := by dsimp [j]; ring
  have hME : M*E=W := by dsimp only [E]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M
    ((Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit), Matrix.one_mul]
  have hW0 : ‖W-M₀*V‖ ≤ (B*v+j*u)*s := by
    have hx := hdist.2
    change ‖M*E-M₀*V‖ ≤ ‖M‖*‖E-V‖+‖M-M₀‖*‖V‖ at hx
    rw [hME,hVn] at hx
    apply hx.trans
    calc _ ≤ B*(v*s)+(j*s)*u := by gcongr
         _ = (B*v+j*u)*s := by ring
  refine ⟨M₀*V,M₀,hm0,hw0,hq0,(add_le_add hM0 hW0).trans ?_⟩
  linarith only [hs₀]

#print axioms nearby_equilibrium

end HebbianCompactRepair
