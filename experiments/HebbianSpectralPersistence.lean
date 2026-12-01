import HebbianClosedPersistence

namespace HebbianSpectralPersistence

open Matrix Set MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianGlobalBounds HebbianClosedPersistence

variable {k n : ℕ} {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- A lower bound for all eigenvalues is a quadratic-form lower bound. -/
private theorem rayleigh_floor {X : Matrix (Fin k) (Fin k) ℝ} (h : X.IsHermitian)
    {b : ℝ} (hb : ∀ i, b ≤ h.eigenvalues i) (v : Fin k → ℝ) :
    b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have heq : X = U D := h.spectral_theorem
  have hd : (D - b • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
    have he : b • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (fun _ => b) := by
      ext i j
      by_cases hij : i=j <;> simp [hij, Matrix.diagonal]
    rw [he, show D = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) from rfl,
      Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    simpa using sub_nonneg.mpr (hb i)
  have hu : U (D-b • 1) = X-b • 1 := by rw [map_sub, map_smul, map_one, ← heq]
  have hp : (X-b • 1).PosSemidef := by rw [← hu]; exact hd.mul_mul_conjTranspose_same _
  have hh := hp.dotProduct_mulVec_nonneg v
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hh

/-- Either the sharp lower envelope holds, or the actual least eigenvalue is at most
a fixed multiple of exp(-2t) at every nonnegative time. -/
theorem spectral_dichotomy (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    TailFloor τ ℓ M ∨ ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, ∃ i : Fin k,
      (∀ j, (sol t ht).1.isHermitian.eigenvalues i ≤ (sol t ht).1.isHermitian.eigenvalues j) ∧
      (sol t ht).1.isHermitian.eigenvalues i ≤ D*Real.exp (-2*t) := by
  classical
  obtain ⟨K,hK,hinit⟩ := HebbianEigenvolumePersistence.defect_initial_lower sol hτ
  rcases persistence_or_decay hτ hhalf hA sol hℓ hAlo hK hinit with h | h
  · exact Or.inl h
  right
  refine ⟨Real.sqrt (K/(2*τ)), Real.sqrt_nonneg _, ?_⟩
  intro t ht
  let Y := (sol t ht).1
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ Y.isHermitian.eigenvalues
    ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hmin (j) := hi j (Finset.mem_univ j)
  refine ⟨i,hmin,?_⟩
  have hx := h t ht _ (Y.eigenvalues_pos i) (rayleigh_floor Y.isHermitian hmin)
  let b := Y.isHermitian.eigenvalues i
  change 2*τ*b^2 ≤ Real.exp (-4*t)*K at hx
  change b ≤ Real.sqrt (K/(2*τ))*Real.exp (-2*t)
  have hden : 0 < 2*τ := by positivity
  have hz : Real.exp (-2*t)^2 = Real.exp (-4*t) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hs : b^2 ≤ (Real.sqrt (K/(2*τ))*Real.exp (-2*t))^2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hK hden.le), hz, div_mul_eq_mul_div,
      le_div_iff₀ hden]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity) hs

/-- On the fixed scalar-feedback slice, Lebesgue-almost every weight matrix
gives the tail estimate, regardless of the spectrum of A. -/
theorem ae_isotropic_tail (hkn : k ≤ n) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∀ᵐ w : Fin k → Fin n → ℝ, ∀ (m : ℝ), 0 < m →
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = w → Matrix.of (M 0) = m • (1 : Matrix (Fin k) (Fin k) ℝ) →
        TailFloor τ ℓ M := by
  let e := Fin.castLEEmb hkn
  let E : Matrix (Fin n) (Fin k) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Equiv.refl _) e
  have he : Eᵀ * E = 1 := by
    rw [show Eᵀ * E = (Eᵀ).submatrix id ((Equiv.refl _).symm ∘ e) from
      Matrix.mul_submatrix_one (Equiv.refl _) e Eᵀ]
    simp [E, Matrix.transpose_submatrix, Matrix.submatrix_submatrix]
  have hpair := HebbianEigenvolumePersistence.ae_initial_minor he
  have hw : ∀ᵐ w : Fin k → Fin n → ℝ, (Matrix.of w * E).det ≠ 0 := by
    have hh := Measure.ae_ae_of_ae_prod hpair
    filter_upwards [hh] with w hw
    exact Filter.eventually_const.mp hw
  filter_upwards [hw] with w hminor
  intro m hm W M sol hW hM
  apply isotropic_tail hτ hhalf hA sol hℓ hAlo hm hM
  rw [hW]
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (Matrix.of w * E)).mpr (isUnit_iff_ne_zero.mpr hminor))
  apply Matrix.PosDef.mul_conjTranspose_self (Matrix.of w)
  intro x y hxy
  apply hinj
  simp only [← Matrix.vecMul_vecMul, hxy]

end HebbianSpectralPersistence
