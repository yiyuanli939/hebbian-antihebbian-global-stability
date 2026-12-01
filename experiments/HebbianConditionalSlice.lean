import HebbianConditionalEnergy

namespace HebbianConditionalSlice
open Matrix Set Filter HebbianConditionalEnergy
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianEndpointSecant (Mat midpoint)
variable {k n : ℕ} {τ : ℝ} {A : Mat n n}
variable {W₁ W₂ : ℝ → Fin k → Fin n → ℝ} {M₁ M₂ : ℝ → Fin k → Fin k → ℝ}

private theorem product_difference (M N : Mat k k) (F H : Mat k n) :
    N*H-M*F = midpoint M N*(H-F)+(N-M)*midpoint F H := by
  simp only [HebbianEndpointSecant.midpoint,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_add]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def withinAt (τ : ℝ) (A : Mat n n) (W : ℝ → Fin k → Fin n → ℝ)
    (M : ℝ → Fin k → Fin k → ℝ) (I : Set ℝ) (t : ℝ) : Prop :=
  (Matrix.of (M t)).PosDef ∧
    HasDerivWithinAt W (Matrix.of.symm (rhsW A (Matrix.of (W t)) (Matrix.of (M t)))) I t ∧
    HasDerivWithinAt M (Matrix.of.symm (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)))) I t

/-- Exact differential inequality for two actual solutions. No bound on either inverse feedback
is needed for this inequality, and the feedback matrices can fail to commute. -/
theorem weighted_energy_rate_at (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {I : Set ℝ} {t : ℝ} (h₁ : withinAt τ A W₁ M₁ I t) (h₂ : withinAt τ A W₂ M₂ I t) :
    ∃ b : ℝ, 0 ≤ b ∧ HasDerivWithinAt
      (fun u => Real.exp (4*u)*energy τ (Matrix.of (W₂ u)-Matrix.of (W₁ u))
        (Matrix.of (M₂ u)-Matrix.of (M₁ u))) b I t := by
  let X (u : ℝ) := Matrix.of (W₂ u)-Matrix.of (W₁ u)
  let Y (u : ℝ) := Matrix.of (M₂ u)-Matrix.of (M₁ u)
  let B₁ := Matrix.of (W₁ t)
  let B₂ := Matrix.of (W₂ t)
  let N₁ := Matrix.of (M₁ t)
  let N₂ := Matrix.of (M₂ t)
  let F₁ := N₁⁻¹*B₁
  let F₂ := N₂⁻¹*B₂
  let D := F₂-F₁
  let F := midpoint F₁ F₂
  let B := midpoint N₁ N₂
  let V := (2:ℝ) • (D*A-X t)
  let U := τ⁻¹ • (D*A*Fᵀ+F*A*Dᵀ-Y t)
  have hp₁ : N₁.PosDef := h₁.1
  have hp₂ : N₂.PosDef := h₂.1
  have hB : B.PosSemidef := (hp₁.posSemidef.add hp₂.posSemidef).smul (by norm_num : 0 ≤ (2:ℝ)⁻¹)
  have hY : (Y t).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hp₂.isHermitian.sub hp₁.isHermitian)
  have hX : X t = B*D+Y t*F := by
    have h := product_difference N₁ N₂ F₁ F₂
    rw [show N₁*F₁=B₁ by dsimp only [F₁]; rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp₁.isUnit),Matrix.one_mul],
      show N₂*F₂=B₂ by dsimp only [F₂]; rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp₂.isUnit),Matrix.one_mul]] at h
    exact h
  have hV : rhsW A B₂ N₂ - rhsW A B₁ N₁ = V := by
    simp only [rhsW,V,D,F₁,F₂,X,← smul_sub,Matrix.sub_mul]
    congr 1
    abel
  have hi₁ := (Matrix.isHermitian_iff_isSymm.mp hp₁.inv.isHermitian).eq
  have hi₂ := (Matrix.isHermitian_iff_isSymm.mp hp₂.inv.isHermitian).eq
  have hU : rhsM τ A B₂ N₂ - rhsM τ A B₁ N₁ = U := by
    have hh := HebbianEndpointSecant.gram_difference A F₁ F₂
    change τ⁻¹ • (_ - N₂) - τ⁻¹ • (_ - N₁) = τ⁻¹ • (_ - (N₂-N₁))
    rw [← smul_sub]
    congr 1
    change F₂*A*F₂ᵀ-F₁*A*F₁ᵀ = D*A*Fᵀ+F*A*Dᵀ at hh
    rw [← hh]
    simp only [F₁,F₂,Matrix.transpose_mul,hi₁,hi₂,Matrix.mul_assoc]
    abel
  have hdX := self_deriv (X:=X) (t:=t) V (K:=I) (fun i j => by
    rw [← hV]
    exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₂.2.1 i) j).sub
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₁.2.1 i) j))
  have hdY := self_deriv (X:=Y) (t:=t) U (K:=I) (fun i j => by
    rw [← hU]
    exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₂.2.2 i) j).sub
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₁.2.2 i) j))
  have hbal := energy_rate hτ (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hY hX
  have hd := (((hasDerivWithinAt_id t (I)).const_mul 4).exp).mul (hdX.sub (hdY.const_mul τ))
  let rhs := 4*(B*(D*A*Dᵀ)).trace+2*(1-2*τ)*pair (Y t) (Y t)
  have hn : 0 ≤ rhs := by
    dsimp [rhs]
    have := drive_nonneg hA.posSemidef hB D
    have := pair_self_nonneg (Y t)
    have hc : 0 ≤ 1-2*τ := by linarith
    positivity
  refine ⟨Real.exp (4*t)*rhs,mul_nonneg (Real.exp_pos _).le hn,hd.congr_deriv ?_⟩
  change 2*pair (X t) V-τ*(2*pair (Y t) U)+4*energy τ (X t) (Y t)=rhs at hbal
  change Real.exp (4*t)*(4*1)*(pair (X t) (X t)-τ*pair (Y t) (Y t))+
    Real.exp (4*t)*(2*pair (X t) V-τ*(2*pair (Y t) U)) = _
  rw [← hbal]
  unfold energy
  ring

theorem weighted_energy_rate (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (h₁ : IsSolution τ A W₁ M₁) (h₂ : IsSolution τ A W₂ M₂) {t : ℝ} (ht : 0 ≤ t) :
    ∃ b : ℝ, 0 ≤ b ∧ HasDerivWithinAt
      (fun u => Real.exp (4*u)*energy τ (Matrix.of (W₂ u)-Matrix.of (W₁ u))
        (Matrix.of (M₂ u)-Matrix.of (M₁ u))) b (Ici 0) t := by
  exact weighted_energy_rate_at hτ hhalf hA (h₁ t ht) (h₂ t ht)

/-- On a common initial-feedback slice, projection to the rectangular weights
at any time preserves the initial squared separation after scaling by exp(4t). -/
theorem slice_lower (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (h₁ : IsSolution τ A W₁ M₁) (h₂ : IsSolution τ A W₂ M₂)
    (hm : M₂ 0=M₁ 0) {t : ℝ} (ht : 0 ≤ t) :
    pair (Matrix.of (W₂ 0)-Matrix.of (W₁ 0)) (Matrix.of (W₂ 0)-Matrix.of (W₁ 0)) ≤
      Real.exp (4*t)*energy τ (Matrix.of (W₂ t)-Matrix.of (W₁ t))
        (Matrix.of (M₂ t)-Matrix.of (M₁ t)) := by
  let f (u : ℝ) := Real.exp (4*u)*energy τ (Matrix.of (W₂ u)-Matrix.of (W₁ u))
        (Matrix.of (M₂ u)-Matrix.of (M₁ u))
  have hd (u : ℝ) (hu : 0 ≤ u) := weighted_energy_rate hτ hhalf hA h₁ h₂ hu
  have hmon : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun u hu => (hd u hu).choose_spec.2.continuousWithinAt)
    · intro u hu
      exact ((hd u (interior_subset hu)).choose_spec.2.mono interior_subset).differentiableWithinAt
    intro u hu
    have hi : 0 < u := by simpa only [interior_Ici,mem_Ioi] using hu
    have hh := (hd u hi.le).choose_spec
    rw [hh.2.hasDerivAt (Ici_mem_nhds hi) |>.deriv]
    exact hh.1
  have h := hmon (a:=0) (b:=t) (by simp) ht ht
  simpa [f,hm,energy,pair] using h

end HebbianConditionalSlice
