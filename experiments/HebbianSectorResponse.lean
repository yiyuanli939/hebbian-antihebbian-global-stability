import HebbianFloorContact
import HebbianStationaryRank

namespace HebbianSectorResponse

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianSpectralPeeling

variable {k n : ℕ}

private theorem col_mul (W : Matrix (Fin k) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : (W * P).col j = W *ᵥ P.col j := by
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]

private theorem energy_eq (W : Matrix (Fin k) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    ((W * P) * (W * P)ᵀ).trace = ∑ j, ∑ i, (W *ᵥ P.col j) i ^ 2 := by
  simp only [← col_mul]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col, pow_two]
  exact Finset.sum_comm

/-- Energy derivative for an entire eigenvalue block, allowing repeated input
eigenvalues. The columns of P may be any set in the same eigenspace. -/
theorem sector_energy_deriv {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ j, A *ᵥ P.col j = μ • P.col j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u => ((Matrix.of (W u) * P) * (Matrix.of (W u) * P)ᵀ).trace)
      (∑ j, -4 * (((Matrix.of (W t) * P).col j) ⬝ᵥ
        ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ ((Matrix.of (W t) * P).col j))))
      (Set.Ici 0) t := by
  simp only [energy_eq, col_mul]
  exact HasDerivWithinAt.fun_sum fun j _ => response_energy_deriv sol (hP j) ht


/-- The complete minimum-eigenvalue sector energy is nonincreasing on the floor. -/
theorem sector_energy_antitone {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (P : Matrix (Fin n) (Fin n) ℝ)
    (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hf : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef) :
    AntitoneOn (fun u => ((Matrix.of (W u) * P) * (Matrix.of (W u) * P)ᵀ).trace)
      (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [energy_eq]
  exact Finset.sum_le_sum fun j _ => response_energy_antitone sol (he j) hf ha hb hab

/-- Equality in the block derivative forces the whole response image into
the μ-eigenspace of M, including for a rank-deficient response. -/
theorem sector_equality {μ : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (B : Matrix (Fin k) (Fin n) ℝ) (hM : M.PosDef) (hgap : (M - μ • 1).PosSemidef)
    (heq : (∑ j, -4 * (B.col j ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ B.col j))) = 0) :
    M * B = μ • B := by
  have hpsd := inverse_gap_posSemidef hM hgap
  have hsign (j : Fin n) : -4 * (B.col j ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ B.col j)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (B.col j)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hsign j)).mp heq
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_single_one]
  exact (zero_dissipation_iff (B.col j) hM hgap).mp (hz j (Finset.mem_univ j))


/-- At a positive-time stationary point of the actual ODE, the energy of
the full lowest input eigenspace is μ² times an integer in [0,k]. -/
theorem solution_stationary_sector_rank {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hτ : τ ≠ 0) (hμ : 0 < μ)
    (hA : (A - μ • 1).PosSemidef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : Pᵀ = P) (hi : P * P = P) (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hfix : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u)
    (hf : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef)
    {t : ℝ} (ht : 0 < t)
    (hG : (Matrix.of (W t) * (Matrix.of (W t))ᵀ - (μ^2) • 1).PosSemidef)
    (hstat : deriv (fun s => ((Matrix.of (W s) * P) * (Matrix.of (W s) * P)ᵀ).trace) t = 0) :
    let B := Matrix.of (W t) * P
    (∀ x, (B * Bᵀ) *ᵥ (B *ᵥ x) = μ^2 • (B *ᵥ x)) ∧
      ∃ r : ℕ, r ≤ k ∧ (B * Bᵀ).trace = μ^2 * (r : ℝ) := by
  let B := Matrix.of (W t) * P
  have hd := (sector_energy_deriv sol P he ht.le).hasDerivAt (Ici_mem_nhds ht)
  have heq := sector_equality B (sol t ht.le).1 (hf t ht.le) (hd.deriv.symm.trans hstat)
  have hp (x : Fin n → ℝ) := HebbianFloorContact.pinning_of_solution_contact
    sol hτ hμ hA hf ht (B *ᵥ x)
    (by rw [Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec]) hG
  have hpin := HebbianStationaryRank.pinning_restrict_input (Matrix.of (W t)) P μ hs hi
    (fun x => hfix _ (hp x).1) (fun x => (hp x).2)
  exact ⟨hpin, HebbianStationaryRank.trace_eq_scaled_rank B hμ
    (HebbianStationaryRank.cubic_of_image_pinning B μ hpin)⟩

end HebbianSectorResponse
