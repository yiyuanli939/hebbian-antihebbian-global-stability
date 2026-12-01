import HebbianEquilibriumCluster

namespace HebbianClusterTrace

open Matrix Set Filter
open scoped Topology

/-- Every eigenvalue of the compressed equilibrium operator occurs in the input. -/
theorem equilibrium_eigenvalues {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.PosDef) (hN : N.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = N * F) :
    ∃ s : Fin k → Fin n, ∀ i, hA.isHermitian.eigenvalues (s i) = hN.isHermitian.eigenvalues i := by
  classical
  have htr : A * Fᵀ = Fᵀ * N := by
    simpa only [transpose_mul,(Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      (Matrix.isHermitian_iff_isSymm.mp hN.isHermitian).eq] using congrArg Matrix.transpose hFA
  have hvals (i : Fin k) : ∃ j, hA.isHermitian.eigenvalues j = hN.isHermitian.eigenvalues i := by
    let v : Fin k → ℝ := hN.isHermitian.eigenvectorBasis i
    have hv : v ≠ 0 := by
      simpa [v] using hN.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    have he : N *ᵥ v = hN.isHermitian.eigenvalues i • v :=
      hN.isHermitian.mulVec_eigenvectorBasis i
    have hev : Module.End.HasEigenvector (Matrix.toLin' A) (hN.isHermitian.eigenvalues i) (Fᵀ *ᵥ v) := by
      constructor
      · apply Module.End.mem_eigenspace_iff.mpr
        change A *ᵥ (Fᵀ *ᵥ v) = _
        rw [Matrix.mulVec_mulVec,htr,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
      · intro hz
        apply hv
        calc
          v = F *ᵥ (Fᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec,hF,Matrix.one_mulVec]
          _ = 0 := by rw [hz,Matrix.mulVec_zero]
    have hmem := (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
    change _ ∈ spectrum ℝ (Matrix.toLinAlgEquiv' A) at hmem
    rwa [AlgEquiv.spectrum_eq,hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  choose s hs using hvals
  exact ⟨s,hs⟩

/-- The trace of the output operator in an orthonormal invariant row frame
lies in the finite set of sums of k input eigenvalues, allowing repetitions. -/
theorem equilibrium_trace_values {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.PosDef) (hN : N.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = N * F) :
    ∃ s : Fin k → Fin n, N.trace = ∑ i, hA.isHermitian.eigenvalues (s i) := by
  obtain ⟨s,hs⟩ := equilibrium_eigenvalues hA hN hF hFA
  refine ⟨s,?_⟩
  rw [hN.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_congr rfl fun i _ => by simpa using (hs i).symm

/-- A continuous real observable with finitely many possible values on a
connected cluster set takes one common value there. -/
theorem constant_on_connected_clusters {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD : IsConnected D) {g : X → ℝ} (hg : ContinuousOn g D)
    {V : Set ℝ} (hV : V.Finite) (hval : ∀ x ∈ D, g x ∈ V) :
    ∃ b, ∀ x ∈ D, g x = b := by
  classical
  let _ := hV.fintype
  let P (i : V) : Set ℝ := {i.val}
  have hgD := hD.image g hg
  obtain ⟨i,hi⟩ := HebbianEquilibriumCluster.connected_cluster_one_family hgD P
    (fun _ => isClosed_singleton) (fun a b hab => by
      apply Set.disjoint_singleton.mpr
      exact fun he => hab (Subtype.ext he)) (by
      rintro _ ⟨x,hx,rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨_,hval x hx⟩,rfl⟩)
  exact ⟨i.val, fun x hx => hi ⟨x,hx,rfl⟩⟩

end HebbianClusterTrace
