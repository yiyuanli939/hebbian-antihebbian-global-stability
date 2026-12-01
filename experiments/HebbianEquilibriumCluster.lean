import hebbian_lemmas
import HebbianOrbitEnd

/-! The end of the compact-orbit argument, in the row-span and matrix
coordinates of the official problem. A constant solution yields a reducing
rank-k subspace. An additional high-eigenspace inclusion picks the principal one. -/
namespace HebbianEquilibriumCluster

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ} {τ c : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}

/-- At equilibrium the row filter intertwines the input and output operators. -/
theorem equilibrium_intertwines (hM : M.PosDef) (hw : rhsW A W M = 0) :
    (M⁻¹ * W) * A = M * (M⁻¹ * W) := by
  have hw' : M⁻¹ * W * A = W := sub_eq_zero.mp <|
    (smul_eq_zero.mp hw).resolve_left (by norm_num)
  rw [hw', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.one_mul]

/-- Row-space invariance in precisely the function-space span used by main. -/
theorem rowSpan_invariant {F : Matrix (Fin k) (Fin n) ℝ} (hA : Aᵀ = A) (hM : Mᵀ = M)
    (hf : F * A = M * F) :
    ∀ v ∈ Submodule.span ℝ (Set.range fun i => F i),
      Matrix.toLin' A v ∈ Submodule.span ℝ (Set.range fun i => F i) := by
  have he : A * Fᵀ = Fᵀ * M := by
    simpa only [Matrix.transpose_mul, hA, hM] using congrArg Matrix.transpose hf
  change ∀ v ∈ Submodule.span ℝ (Set.range Fᵀ.col),
    Matrix.toLin' A v ∈ Submodule.span ℝ (Set.range Fᵀ.col)
  rw [← Matrix.range_toLin']
  rintro _ ⟨u,rfl⟩
  refine ⟨Matrix.toLin' M u, ?_⟩
  rw [← Matrix.toLin'_mul_apply, ← he, Matrix.toLin'_mul_apply]

/-- The dimension of this row space is the number of outputs. -/
theorem rowSpan_finrank {F : Matrix (Fin k) (Fin n) ℝ} (hf : F * Fᵀ = 1) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => F i)) = k := by
  have hi : Function.LeftInverse (Matrix.toLin' F) (Matrix.toLin' Fᵀ) := by
    intro x
    rw [← Matrix.toLin'_mul_apply, hf]
    simp
  change Module.finrank ℝ (Submodule.span ℝ (Set.range Fᵀ.col)) = k
  rw [← Matrix.range_toLin', LinearMap.finrank_range_of_inj hi.injective]
  simp

/-- Principal selection reduces to containment of all input eigenspaces above
the threshold; equality of dimensions supplies the reverse containment. -/
theorem principal_of_high_eigenspaces {F : Matrix (Fin k) (Fin n) ℝ}
    (hf : F * Fᵀ = 1) (hk : Module.finrank ℝ (topSpace A c) = k)
    (hhigh : ∀ μ > c, Module.End.eigenspace (Matrix.toLin' A) μ ≤
      Submodule.span ℝ (Set.range fun i => F i)) :
    Submodule.span ℝ (Set.range fun i => F i) = topSpace A c := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact iSup_le fun μ => iSup_le (hhigh μ)
  · rw [hk, rowSpan_finrank hf]

/-- A nonprincipal equilibrium misses an entire eigenvector above the
threshold. Orthogonally removing its row-space component preserves the
eigenvalue even when the high input eigenspace has multiplicity. -/
theorem missing_high_eigenvector {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : Aᵀ = A) (hM : Mᵀ = M) (hF : F * Fᵀ = 1) (hFA : F * A = M * F)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => F i) ≠ topSpace A c) :
    ∃ μ > c, ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v ∧ F *ᵥ v = 0 := by
  have h := mt (principal_of_high_eigenspaces hF hk) hwrong
  push Not at h
  obtain ⟨μ,hμ,hn⟩ := h
  obtain ⟨v,hev,hv⟩ := Set.not_subset.mp hn
  let P := Fᵀ * F
  have htr : A * Fᵀ = Fᵀ * M := by
    simpa only [transpose_mul,hA,hM] using congrArg Matrix.transpose hFA
  have hAP : A * P = P * A := by
    change A * (Fᵀ * F) = (Fᵀ * F) * A
    rw [← Matrix.mul_assoc, htr, Matrix.mul_assoc, ← hFA, ← Matrix.mul_assoc]
  have hFP : F * P = F := by
    change F * (Fᵀ * F) = F
    rw [← Matrix.mul_assoc, hF, Matrix.one_mul]
  have hev' : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hev
  refine ⟨μ,hμ,v - P *ᵥ v,?_,?_,?_⟩
  · intro hz
    apply hv
    rw [sub_eq_zero.mp hz]
    change P *ᵥ v ∈ Submodule.span ℝ (Set.range Fᵀ.col)
    rw [← Matrix.range_toLin']
    exact ⟨F *ᵥ v, Matrix.mulVec_mulVec v Fᵀ F⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAP, ← Matrix.mulVec_mulVec, hev',
      Matrix.mulVec_smul, smul_sub]
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hFP, sub_self]

/-- Nonprincipal selection also gives a selected output eigenvalue below or
at the threshold. Together with the omitted high direction, this supplies
the strict spectral inequality for the unstable column of the Jacobian. -/
theorem selected_low_eigenvalue {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : Aᵀ = A) (hp : M.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = M * F)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => F i) ≠ topSpace A c) :
    ∃ i, hp.isHermitian.eigenvalues i ≤ c := by
  classical
  by_contra! hall
  apply hwrong
  apply Submodule.eq_of_le_of_finrank_eq
  swap
  · rw [rowSpan_finrank hF, hk]
  let U : Matrix (Fin k) (Fin k) ℝ := hp.isHermitian.eigenvectorUnitary
  have hM := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
  have htr : A * Fᵀ = Fᵀ * M := by
    simpa only [transpose_mul,hA,hM] using congrArg Matrix.transpose hFA
  have hcols : LinearMap.range (Matrix.toLin' (Fᵀ * U)) ≤ topSpace A c := by
    rw [Matrix.range_toLin', Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply (le_iSup_of_le (hp.isHermitian.eigenvalues j)
      (le_iSup_of_le (hall j) le_rfl) :
      Module.End.eigenspace (Matrix.toLin' A) (hp.isHermitian.eigenvalues j) ≤ topSpace A c)
    apply Module.End.mem_eigenspace_iff.mpr
    change A *ᵥ (Fᵀ *ᵥ U.col j) = _ • (Fᵀ *ᵥ U.col j)
    rw [Matrix.mulVec_mulVec,htr,← Matrix.mulVec_mulVec]
    have hej : M *ᵥ U.col j = hp.isHermitian.eigenvalues j • U.col j :=
      hp.isHermitian.mulVec_eigenvectorBasis j
    rw [hej, Matrix.mulVec_smul]
  change Submodule.span ℝ (Set.range Fᵀ.col) ≤ topSpace A c
  rw [← Matrix.range_toLin']
  rintro _ ⟨x,rfl⟩
  apply hcols
  refine ⟨star U *ᵥ x, ?_⟩
  change (Fᵀ * U) *ᵥ (star U *ᵥ x) = Fᵀ *ᵥ x
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    (show U * star U = 1 from Unitary.coe_mul_star_self hp.isHermitian.eigenvectorUnitary),
    Matrix.mul_one]

/-- A constant path from the physical hull is an equilibrium with an
orthonormal filter and invariant row space. Constancy on [0,∞) suffices. -/
theorem constant_solution {w : ℝ → Fin k → Fin n → ℝ} {m : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A w m) (hτ : τ ≠ 0) (hA : A.PosDef)
    (hw : ∀ s ≥ 0, w s = w 0) (hm : ∀ s ≥ 0, m s = m 0) :
    let W₀ := Matrix.of (w 0)
    let M₀ := Matrix.of (m 0)
    let F := M₀⁻¹ * W₀
    M₀.PosDef ∧ rhsW A W₀ M₀ = 0 ∧ rhsM τ A W₀ M₀ = 0 ∧ F * Fᵀ = 1 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => F i)) = k ∧
      ∀ v ∈ Submodule.span ℝ (Set.range fun i => F i),
        Matrix.toLin' A v ∈ Submodule.span ℝ (Set.range fun i => F i) := by
  have h0 := HebbianOrbitEnd.recover_physical_equilibrium
    (W := fun t => Matrix.of (w t)) (M := fun t => Matrix.of (m t)) sol
    (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t ht => by simpa only [add_zero] using congrArg Matrix.of (hw t ht))
    (fun t ht => by simpa only [add_zero] using congrArg Matrix.of (hm t ht)) 0 le_rfl
  have hp := (sol 0 le_rfl).1
  have ho := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ A _ _ hp h0.2.2.1 h0.2.2.2
  exact ⟨hp,h0.2.2.1,h0.2.2.2,ho,rowSpan_finrank ho,rowSpan_invariant
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
    (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
    (equilibrium_intertwines hp h0.2.2.1)⟩

/-- The physical cluster set of a continuous forward curve with a compact
absorbing set is connected. This proof never assumes the trajectory has a
backward physical flow. -/
theorem connected_physical_clusters {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {f : ℝ → X} (hf : ContinuousOn f (Ici 0)) {K : Set X}
    (hK : IsCompact K) (hstay : ∀ᶠ t in atTop, f t ∈ K) :
    IsConnected {x | MapClusterPt x atTop f} := by
  let D := {x | MapClusterPt x atTop f}
  have hclosed : IsClosed D := isClosed_setOfPred_clusterPt
  have hatt := hK.tendsto_nhdsSet_of_mapClusterPt (s' := D) hstay (fun _ _ h => h)
  obtain ⟨p,_,hp⟩ := hK.exists_mapClusterPt_of_frequently hstay.frequently
  refine ⟨⟨p,hp⟩, (isPreconnected_iff_subset_of_fully_disjoint_closed hclosed).mpr ?_⟩
  intro u v hu hv hcov hd
  obtain ⟨U,V,hU,hV,huU,hvV,hUV⟩ := normal_separation hu hv hd
  have hev : ∀ᶠ t in atTop, f t ∈ U ∪ V :=
    hatt.eventually ((hU.union hV).mem_nhdsSet.mpr (hcov.trans (Set.union_subset_union huU hvV)))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hev
  let T₀ := max T 0
  have hpre : IsPreconnected (f '' Ici T₀) :=
    isPreconnected_Ici.image f (hf.mono (Ici_subset_Ici.mpr (le_max_right _ _)))
  have hsub : f '' Ici T₀ ⊆ U ∪ V := by
    rintro _ ⟨t,ht,rfl⟩
    exact hT t ((le_max_left _ _).trans ht)
  have exclude (a b : Set X) (hab : Disjoint a b) (hb : IsOpen b)
      (hfa : f '' Ici T₀ ⊆ a) : Disjoint D b := by
    apply Set.disjoint_left.mpr
    intro x hx hxb
    have hfreq := (show MapClusterPt x atTop f from hx).frequently (hb.mem_nhds hxb)
    obtain ⟨t,ht,htb⟩ := frequently_atTop.mp hfreq T₀
    exact Set.disjoint_left.mp hab (hfa ⟨t,ht,rfl⟩) htb
  rcases hpre.subset_or_subset hU hV hUV hsub with h | h
  · exact Or.inl (fun _ hx => (hcov hx).resolve_right
      (fun hxv => Set.disjoint_left.mp (exclude U V hUV hV h) hx (hvV hxv)))
  · exact Or.inr (fun _ hx => (hcov hx).resolve_left
      (fun hxu => Set.disjoint_left.mp (exclude V U hUV.symm hU h) hx (huU hxu)))

/-- A nonempty connected cluster set contained in finitely many disjoint closed
families is contained in a single family, even when the families are infinite. -/
theorem connected_cluster_one_family {X I : Type*} [TopologicalSpace X] [Finite I]
    {s : Set X} (hs : IsConnected s) (P : I → Set X) (hcl : ∀ i, IsClosed (P i))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (hcov : s ⊆ ⋃ i, P i) :
    ∃ i, s ⊆ P i := by
  classical
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov hx)
  let R : Set X := ⋃ j : {j : I // j ≠ i}, P j.val
  have hcR : IsClosed R := isClosed_iUnion_of_finite fun j => hcl j.val
  have hdis : Disjoint (P i) R := by
    apply Set.disjoint_iUnion_right.mpr
    exact fun j => hd (Ne.symm j.property)
  have hcov' : s ⊆ P i ∪ R := by
    intro y hy
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcov hy)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  have h := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
    (P i) R (hcl i) hcR hcov' (by rw [hdis.inter_eq, Set.inter_empty])
  exact ⟨i,h.resolve_right (fun hR => Set.disjoint_left.mp hdis hi (hR hx))⟩

end HebbianEquilibriumCluster
