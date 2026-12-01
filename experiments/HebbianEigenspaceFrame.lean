import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianEigenspaceFrame

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped RealInnerProductSpace

/-- An eigenvalue of geometric multiplicity at least k supplies the orthonormal
column frame in the eigenvolume estimates. Symmetry of A is unnecessary here. -/
theorem of_multiplicity {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hk : k ≤ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)) :
    ∃ E : Matrix (Fin n) (Fin k) ℝ, A * E = μ • E ∧ Eᵀ * E = 1 := by
  classical
  let S := Module.End.eigenspace (Matrix.toLin' A) μ
  let q := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let V := S.map q.toLinearMap
  have hd : k ≤ Module.finrank ℝ V := by
    simpa only [V, LinearEquiv.finrank_map_eq] using hk
  let b := stdOrthonormalBasis ℝ V
  let u (i : Fin k) := b (Fin.castLE hd i)
  let E : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun r i => (u i).val r
  refine ⟨E, ?_, ?_⟩
  · ext r i
    obtain ⟨v, hv, he⟩ := (u i).property
    have he' : v = (u i).val.ofLp := congrArg q.symm he
    rw [he'] at hv
    exact congrFun (Module.End.mem_eigenspace_iff.mp hv) r
  · ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hd i) (Fin.castLE hd j)
    change ⟪(u i).val, (u j).val⟫ = _ at h
    change (∑ l, (u i).val l * (u j).val l) = if i = j then 1 else 0
    calc
      _ = ⟪(u i).val, (u j).val⟫ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = _ := by simpa only [Fin.castLE_inj] using h

/-- Every eigenvalue with nonzero geometric multiplicity is positive for a
positive definite input. -/
theorem positive_of_multiplicity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ : ℝ} (hpos : 0 < Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)) :
    0 < μ := by
  have hm : Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
    intro he
    change Module.End.eigenspace (Matrix.toLin' A) μ = ⊥ at he
    rw [he, finrank_bot] at hpos
    exact (lt_irrefl 0) hpos
  have hs := hm.mem_spectrum
  change μ ∈ spectrum ℝ (Matrix.toLinAlgEquiv' A) at hs
  rw [AlgEquiv.spectrum_eq, hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i,rfl⟩ := hs
  exact hA.eigenvalues_pos i

/-- If one eigenspace above the cutoff already has the full requested dimension,
it fills the principal space and its eigenvalue bounds the whole spectrum. -/
theorem flat_top_cap {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {c μ : ℝ} (hc : c < μ) (hk : 0 < k) (htop : Module.finrank ℝ (topSpace A c) = k)
    (hmult : k ≤ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)) :
    0 < μ ∧ (μ • 1 - A).PosSemidef := by
  classical
  let f : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' A
  have below {r : ℝ} (hr : c < r) : f.eigenspace r ≤ topSpace A c :=
    le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  have filled : f.eigenspace μ = topSpace A c :=
    Submodule.eq_of_le_of_finrank_eq (below hc)
      (le_antisymm (Submodule.finrank_mono (below hc)) (htop ▸ hmult))
  have spectrum_transfer (r : ℝ) : f.HasEigenvalue r ↔ r ∈ spectrum ℝ A := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    change r ∈ spectrum ℝ (Matrix.toLinAlgEquiv' A) ↔ r ∈ spectrum ℝ A
    rw [AlgEquiv.spectrum_eq]
  refine ⟨positive_of_multiplicity hA (hk.trans_le hmult), ?_⟩
  have bound (j : Fin n) : hA.isHermitian.eigenvalues j ≤ μ := by
    by_contra! h
    let r := hA.isHermitian.eigenvalues j
    have hr := (spectrum_transfer r).mpr (hA.isHermitian.eigenvalues_mem_spectrum_real j)
    have hincl : f.eigenspace r ≤ f.eigenspace μ := filled ▸ below (hc.trans h)
    have hd : Disjoint (f.eigenspace r) (f.eigenspace μ) := f.disjoint_genEigenspace h.ne' 1 1
    exact hr (le_antisymm (le_trans (le_inf le_rfl hincl) hd.le_bot) bot_le)
  let H := hA.isHermitian
  let U := Unitary.conjStarAlgAut ℝ _ H.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal (RCLike.ofReal ∘ H.eigenvalues)
  have hs : A = U D := H.spectral_theorem
  have hdiag : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - D).PosSemidef := by
    have he : μ • (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal (fun _ => μ) := by
      ext p q
      by_cases hpq : p = q <;> simp [hpq, diagonal]
    rw [he, show D = diagonal (RCLike.ofReal ∘ H.eigenvalues) from rfl,
      Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    exact fun j => sub_nonneg.mpr (bound j)
  have he : U (μ • 1 - D) = μ • 1 - A := by rw [map_sub, map_smul, map_one, ← hs]
  rw [← he]
  exact hdiag.mul_mul_conjTranspose_same _

#print axioms of_multiplicity
#print axioms positive_of_multiplicity
#print axioms flat_top_cap

end HebbianEigenspaceFrame
