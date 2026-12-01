import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianTopEigenframe

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open scoped MatrixOrder RealInnerProductSpace

/-- The rank-one hypothesis of the official problem supplies a normalized
leading eigenvector and the spectral cap needed by the flat-top argument. -/
theorem exists_leading_frame {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {c : ℝ} (hd : Module.finrank ℝ (topSpace A c) = 1) :
    ∃ (μ : ℝ) (E : Matrix (Fin n) (Fin 1) ℝ), 0 < μ ∧ c < μ ∧
      (μ • 1-A).PosSemidef ∧ A * E = μ • E ∧ Eᵀ * E = 1 := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let h := hA.isHermitian
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) h.eigenvalues Finset.univ_nonempty
  let μ := h.eigenvalues j
  have hmax (i : Fin n) : h.eigenvalues i ≤ μ := hj i (Finset.mem_univ i)
  have hc : c < μ := by
    by_contra! hb
    have htop : topSpace A c = ⊥ := by
      apply le_antisymm _ bot_le
      apply iSup_le
      intro nu
      apply iSup_le
      intro habove
      apply le_of_eq
      by_contra hne
      have he : Module.End.HasEigenvalue (Matrix.toLin' A) nu := hne
      have hm := he.mem_spectrum
      change nu ∈ spectrum ℝ (Matrix.toLinAlgEquiv' A) at hm
      rw [AlgEquiv.spectrum_eq,h.spectrum_real_eq_range_eigenvalues] at hm
      obtain ⟨i,rfl⟩ := hm
      exact (not_lt_of_ge ((hmax i).trans hb)) habove
    have hh : (1:ℕ) = 0 := calc
      1 = Module.finrank ℝ (topSpace A c) := hd.symm
      _ = Module.finrank ℝ (⊥ : Submodule ℝ (Fin n → ℝ)) :=
        congrArg (fun S : Submodule ℝ (Fin n → ℝ) => Module.finrank ℝ S) htop
      _ = 0 := finrank_bot _ _
    exact Nat.one_ne_zero hh
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have hD : A = U D := h.spectral_theorem
  have hdiag : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)-D).PosSemidef := by
    have hs : μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => μ) := by
      ext i l; by_cases hh : i=l <;> simp [hh,Matrix.diagonal]
    rw [hs,show D = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) from rfl,Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr (hmax i)
  have hp : (μ • 1-A).PosSemidef := by
    have ht : U (μ • 1-D) = μ • 1-A := by rw [map_sub,map_smul,map_one,← hD]
    rw [← ht]
    exact hdiag.mul_mul_conjTranspose_same _
  let v := h.eigenvectorBasis j
  let E : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => v i
  refine ⟨μ,E,hA.eigenvalues_pos j,hc,hp,?_,?_⟩
  · ext i l
    exact congrFun (h.mulVec_eigenvectorBasis j) i
  · have hv : ‖v‖ = 1 := h.eigenvectorBasis.orthonormal.norm_eq_one j
    have hs := EuclideanSpace.real_norm_sq_eq v
    rw [hv,one_pow] at hs
    ext i l
    rw [Subsingleton.elim i 0,Subsingleton.elim l 0]
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,E,Matrix.of_apply,Matrix.one_apply_eq,
      sq] using hs.symm

end HebbianTopEigenframe
