import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianOrbitEnd

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ} {τ μ γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Matrix (Fin k) (Fin n) ℝ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}

/-- A frozen path on the physical half-line has zero speed even at its
initial time, by uniqueness of the one-sided derivative. -/
private theorem frozen_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {u : E} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ≥ 0, f s = f 0) (hd : HasDerivWithinAt f u (Ici 0) t) : u = 0 := by
  have hzero : HasDerivWithinAt f 0 (Ici 0) t :=
    (hasDerivWithinAt_const t (Ici 0) (f 0)).congr_of_mem (fun s hs => hf s hs) ht
  exact (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hd hzero

/-- A scalar covariance and a zero feedforward RHS force M=μI whenever
the output Gram is nonsingular. No choice of a row basis is required. -/
theorem scalar_feedback_of_zero_rhs {V : Matrix (Fin k) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} (hN : N.PosDef) (hG : IsUnit (V * Vᵀ).det)
    (h : rhsW (μ • 1) V N = 0) : N = μ • 1 := by
  have h' : (2:ℝ) • (μ • (N⁻¹ * V) - V) = 0 := by
    simpa only [rhsW, Matrix.mul_smul, Matrix.mul_one] using h
  have hw : μ • (N⁻¹ * V) = V :=
    sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left (by norm_num))
  have hn := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hNV : N * V = μ • V := by
    calc N * V = N * (μ • (N⁻¹ * V)) := congrArg (N * ·) hw.symm
         _ = μ • V := by rw [Matrix.mul_smul, ← Matrix.mul_assoc,
           Matrix.mul_nonsing_inv N hn, Matrix.one_mul]
  let R := Vᵀ * (V * Vᵀ)⁻¹
  have hR : V * R = 1 := by
    change V * (Vᵀ * (V * Vᵀ)⁻¹) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG]
  calc N = N * (V * R) := by rw [hR, Matrix.mul_one]
       _ = μ • (V * R) := by rw [← Matrix.mul_assoc, hNV, Matrix.smul_mul]
       _ = μ • 1 := by rw [hR]

/-- The terminal raised orbit is a single state. One strictly positive
Gram floor is needed only at the initial time. -/
theorem terminal_orbit
    (sol : IsSolution τ (μ • 1) (fun s => Matrix.of.symm (W s))
      (fun s => Matrix.of.symm (M s))) (hW : ∀ t ≥ 0, W t = W 0)
    (hγ : 0 < γ) (hG : (W 0 * (W 0)ᵀ - γ • 1).PosSemidef) :
    ∀ t ≥ 0, W t = W 0 ∧ M t = μ • 1 ∧ M t = M 0 := by
  have hpos : (W 0 * (W 0)ᵀ).PosDef := by
    have hpos₀ := (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).smul hγ
    have he : γ • (1 : Matrix (Fin k) (Fin k) ℝ) + (W 0 * (W 0)ᵀ - γ • 1) =
        W 0 * (W 0)ᵀ := by abel
    exact he ▸ hpos₀.add_posSemidef hG
  have hp (t : ℝ) (ht : 0 ≤ t) : M t = μ • 1 := by
    apply scalar_feedback_of_zero_rhs (V := W t) (sol t ht).1
    · rw [hW t ht]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
    · have hd := (sol t ht).2.1
      have hz := frozen_speed ht (fun s hs => congrArg Matrix.of.symm (hW s hs)) hd
      exact congrArg Matrix.of hz
  exact fun t ht => ⟨hW t ht, hp t ht, (hp t ht).trans (hp 0 le_rfl).symm⟩

/-- Undoing a state translation that is constant along this orbit
transfers both constancy and vanishing of the physical vector field. -/
theorem recover_physical_equilibrium
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (C : ℝ → Matrix (Fin k) (Fin n) ℝ) (D : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (hC : ∀ t ≥ 0, C t = C 0) (hD : ∀ t ≥ 0, D t = D 0)
    (hw : ∀ t ≥ 0, W t + C t = W 0 + C 0) (hm : ∀ t ≥ 0, M t + D t = M 0 + D 0) :
    ∀ t ≥ 0, W t = W 0 ∧ M t = M 0 ∧ rhsW A (W t) (M t) = 0 ∧
      rhsM τ A (W t) (M t) = 0 := by
  have w (s : ℝ) (hs : 0 ≤ s) : W s = W 0 := add_right_cancel (hC s hs ▸ hw s hs)
  have m (s : ℝ) (hs : 0 ≤ s) : M s = M 0 := add_right_cancel (hD s hs ▸ hm s hs)
  intro t ht
  have hs := sol t ht
  refine ⟨w t ht, m t ht, ?_, ?_⟩
  · exact congrArg Matrix.of (frozen_speed ht (fun s h => congrArg Matrix.of.symm (w s h)) hs.2.1)
  · exact congrArg Matrix.of (frozen_speed ht (fun s h => congrArg Matrix.of.symm (m s h)) hs.2.2)

#print axioms scalar_feedback_of_zero_rhs
#print axioms terminal_orbit
#print axioms recover_physical_equilibrium

end HebbianOrbitEnd
