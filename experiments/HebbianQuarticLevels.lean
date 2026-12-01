import HebbianClusterTrace

namespace HebbianQuarticLevels

open Matrix

private theorem power_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (p : ℕ) : (A^p).PosDef :=
  (hA.posSemidef.pow p).posDef_iff_isUnit.mpr (hA.isUnit.pow p)

/-- A concrete finite set depending only on the fixed input and the number of output rows.
Multiplicity counts may be overestimated. Membership suffices for separating energy levels. -/
noncomputable def levels (k : ℕ) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : Finset ℝ :=
  (Finset.univ : Finset (Fin k → Fin n)).image (fun s =>
    (∑ i, (power_posDef hA 4).isHermitian.eigenvalues (s i)) / 8)

theorem intertwines_powers {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (h : F * A = N * F) (p : ℕ) : F * A^p = N^p * F := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- Every orthonormal invariant row frame has a quartic energy in the same fixed
finite set, including for repeated input eigenvalues. -/
theorem equilibrium_mem {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.PosDef) (hN : N.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = N * F) :
    (N^4).trace / 8 ∈ levels k hA := by
  obtain ⟨s,hs⟩ := HebbianClusterTrace.equilibrium_trace_values (power_posDef hA 4)
    (power_posDef hN 4) hF (intertwines_powers hFA 4)
  exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,congrArg (fun x : ℝ => x/8) hs.symm⟩

end HebbianQuarticLevels
