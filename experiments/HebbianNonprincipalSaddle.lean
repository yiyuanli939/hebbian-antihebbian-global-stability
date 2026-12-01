import HebbianUnstableMode
import HebbianEquilibriumCluster
import HebbianPhysicalPullback

/-! Positive unstable eigenvalues for the full physical Jacobian at
every nonprincipal equilibrium, without a choice or simplicity assumption on
the spectral blocks. The eigenvector changes only the rectangular coordinate. -/

namespace HebbianNonprincipalSaddle

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability HebbianPhysicalPath

variable {k n : ℕ} {τ c : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}

/-- For each nonprincipal equilibrium there is a strictly positive real
eigenvalue of the physical Jacobian. Its eigenvector has zero feedback
coordinate, so it belongs to the symmetric-feedback tangent space as well. -/
theorem nonprincipal_positive_jacobian (hτ : τ ≠ 0) (hA : A.PosDef) (hp : M.PosDef)
    (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => (M⁻¹ * W) i) ≠ topSpace A c) :
    let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
    ∃ (d : State k n) (r : ℝ), d ≠ 0 ∧ d.2 = 0 ∧ 0 < r ∧
      fderiv ℝ (field τ A) X d = r • d := by
  have ha := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hm := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
  have hF := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ A W M hp eW eM
  have hFA := HebbianEquilibriumCluster.equilibrium_intertwines hp eW
  obtain ⟨γ,hγ,u,hu₀,hu,hFu⟩ :=
    HebbianEquilibriumCluster.missing_high_eigenvector ha hm hF hFA hk hwrong
  obtain ⟨i,hi⟩ := HebbianEquilibriumCluster.selected_low_eigenvalue ha hp hF hFA hk hwrong
  let μ := hp.isHermitian.eigenvalues i
  let v : Fin k → ℝ := hp.isHermitian.eigenvectorBasis i
  have hv₀ : v ≠ 0 := by
    intro hz
    apply hp.isHermitian.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun hz j
  have hv : M *ᵥ v = μ • v := hp.isHermitian.mulVec_eigenvectorBasis i
  have hWu : W *ᵥ u = 0 := by
    have h := congrArg (fun a => M *ᵥ a) hFu
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit),
      Matrix.one_mul, Matrix.mulVec_zero] using h
  let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
  let r := 2 * (γ/μ-1)
  obtain ⟨hd,hr,hder⟩ := HebbianUnstableMode.jacobian_positive_mode
    hp (hp.eigenvalues_pos i) (lt_of_le_of_lt hi hγ) ha hu hv hWu hu₀ hv₀ eW eM
  exact ⟨d,r,hd,rfl,hr,hder⟩

/-- Coordinate projection onto the upper triangular entries of feedback. -/
noncomputable def pack : State k n →L[ℝ] HebbianPhysicalPullback.State k n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x.1, HebbianPhysicalPullback.upper (Matrix.of x.2))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The linear section that reflects upper triangular entries into the lower half. -/
noncomputable def unpack : HebbianPhysicalPullback.State k n →L[ℝ] State k n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x.1, Matrix.of.symm (symOf x.2))
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      funext i j
      by_cases hij : i ≤ j <;> simp [symOf, hij]
    map_smul' := by
      intro a x
      apply Prod.ext
      · rfl
      funext i j
      by_cases hij : i ≤ j <;> simp [symOf, hij] }

private theorem unpack_pack {x : State k n} (h : (Matrix.of x.2).IsHermitian) :
    unpack (pack x) = x := by
  apply Prod.ext
  · rfl
  funext i j
  change symOf (HebbianPhysicalPullback.upper (Matrix.of x.2)) i j = x.2 i j
  by_cases hij : i ≤ j
  · simp [symOf, HebbianPhysicalPullback.upper, hij]
  · simpa [symOf, HebbianPhysicalPullback.upper, hij] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

/-- The positive mode is an eigenvector in exactly the independent coordinates
in which the official statement takes Lebesgue measure. -/
theorem nonprincipal_packed_jacobian (hτ : τ ≠ 0) (hA : A.PosDef) (hp : M.PosDef)
    (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => (M⁻¹ * W) i) ≠ topSpace A c) :
    let P : HebbianPhysicalPullback.State k n := (Matrix.of.symm W, HebbianPhysicalPullback.upper M)
    ∃ (d : HebbianPhysicalPullback.State k n) (r : ℝ), d ≠ 0 ∧ d.2 = 0 ∧ 0 < r ∧
      fderiv ℝ (HebbianPhysicalPullback.field τ A) P d = r • d := by
  let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
  let P := pack X
  have hPX : unpack P = X := unpack_pack hp.isHermitian
  obtain ⟨d,r,hd,hd₂,hr,he⟩ := nonprincipal_positive_jacobian hτ hA hp eW eM hk hwrong
  have hdu : unpack (pack d) = d := unpack_pack (by
    rw [hd₂]
    exact Matrix.isHermitian_zero)
  refine ⟨pack d,r,?_,?_,hr,?_⟩
  · intro h
    exact hd (by rw [← hdu,h,map_zero])
  · change HebbianPhysicalPullback.upper (Matrix.of d.2) = 0
    rw [hd₂]
    rfl
  · have hreg : DifferentiableAt ℝ (field τ A) (unpack P) := by
      rw [hPX]
      exact (HebbianUnstableMode.field_contDiffAt τ A 1 (z:=X) hp).differentiableAt (by norm_num)
    have hcomp := pack.hasFDerivAt.comp P (hreg.hasFDerivAt.comp P unpack.hasFDerivAt)
    change fderiv ℝ (pack ∘ (field τ A) ∘ unpack) P (pack d) = r • pack d
    rw [hcomp.fderiv]
    change fderiv ℝ (field τ A) X d = r • d at he
    simp only [ContinuousLinearMap.comp_apply,hdu,hPX,he,map_smul]

#print axioms nonprincipal_positive_jacobian
#print axioms nonprincipal_packed_jacobian

end HebbianNonprincipalSaddle
