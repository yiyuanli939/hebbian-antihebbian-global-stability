import HebbianRaiseSector
import HebbianFloorContact

/-!
A frozen spectral block can be raised while retaining the original matrix
dimensions. The vector-field identities are pointwise; these lemmas transport
them to solution paths and recover the next unshifted spectral sector.
-/

namespace HebbianShiftedSolution

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ} {τ : ℝ} {A A' P Q : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Matrix (Fin k) (Fin n) ℝ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}

/-- State translation by constant matrix blocks preserves the official
solution predicate once the two raised right-hand sides match. -/
theorem shifted_solution
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (C : Matrix (Fin k) (Fin n) ℝ) (D : Matrix (Fin k) (Fin k) ℝ)
    (hpos : ∀ t ≥ 0, (M t + D).PosDef)
    (hw : ∀ t ≥ 0, rhsW A' (W t+C) (M t+D) = rhsW A (W t) (M t))
    (hm : ∀ t ≥ 0, rhsM τ A' (W t+C) (M t+D) = rhsM τ A (W t) (M t)) :
    IsSolution τ A' (fun t => Matrix.of.symm (W t+C)) (fun t => Matrix.of.symm (M t+D)) := by
  intro t ht
  obtain ⟨_, dw, dm⟩ := sol t ht
  refine ⟨hpos t ht, ?_, ?_⟩
  · change HasDerivWithinAt _ (Matrix.of.symm (rhsW A' (W t+C) (M t+D))) _ _
    rw [hw t ht]
    exact dw.add_const (Matrix.of.symm C)
  · change HasDerivWithinAt _ (Matrix.of.symm (rhsM τ A' (W t+C) (M t+D))) _ _
    rw [hm t ht]
    exact dm.add_const (Matrix.of.symm D)

/-- Shifts may vary between orbits. Only constancy on the physical
forward time-axis of this orbit is required. -/
theorem shifted_solution_of_frozen
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (C : ℝ → Matrix (Fin k) (Fin n) ℝ) (D : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (hc : ∀ t ≥ 0, C t = C 0) (hd : ∀ t ≥ 0, D t = D 0)
    (hpos : ∀ t ≥ 0, (M t + D t).PosDef)
    (hw : ∀ t ≥ 0, rhsW A' (W t+C t) (M t+D t) = rhsW A (W t) (M t))
    (hm : ∀ t ≥ 0, rhsM τ A' (W t+C t) (M t+D t) = rhsM τ A (W t) (M t)) :
    IsSolution τ A' (fun t => Matrix.of.symm (W t+C t)) (fun t => Matrix.of.symm (M t+D t)) := by
  have base := shifted_solution sol (C 0) (D 0)
    (fun t ht => by simpa only [hd t ht] using hpos t ht)
    (fun t ht => by simpa only [hc t ht, hd t ht] using hw t ht)
    (fun t ht => by simpa only [hc t ht, hd t ht] using hm t ht)
  intro t ht
  obtain ⟨_,dw,dm⟩ := base t ht
  refine ⟨hpos t ht, ?_, ?_⟩
  · change HasDerivWithinAt _ (Matrix.of.symm (rhsW A' (W t+C t) (M t+D t))) _ _
    rw [hc t ht, hd t ht]
    exact dw.congr_of_mem (fun s hs => by rw [hc s hs]) ht
  · change HasDerivWithinAt _ (Matrix.of.symm (rhsM τ A' (W t+C t) (M t+D t))) _ _
    rw [hc t ht, hd t ht]
    exact dm.congr_of_mem (fun s hs => by rw [hd s hs]) ht

/-- Freezing the shifted union of two right sectors freezes the unshifted
second sector. Orthogonality and idempotence enter only through (P+Q)Q=Q. -/
theorem recover_next_frozen {V U C : Matrix (Fin k) (Fin n) ℝ}
    (hPQ : P * Q = 0) (hQ : Q * Q = Q)
    (hf : (V + C) * (P + Q) = (U + C) * (P + Q)) :
    V * Q = U * Q := by
  have eq := congrArg (fun X : Matrix (Fin k) (Fin n) ℝ => X * Q) hf
  change ((V + C) * (P + Q)) * Q = ((U + C) * (P + Q)) * Q at eq
  simpa only [Matrix.mul_assoc, Matrix.add_mul P Q Q, hPQ, hQ, zero_add, Matrix.add_mul,
    add_left_inj] using eq

/-- Pull the raised feedback eigen-equation down to the new block. The
translation may act arbitrarily on the old block, but the new response is
unchanged and has zero component in the feedback correction. -/
theorem recover_next_pin {V C : Matrix (Fin k) (Fin n) ℝ}
    {N D : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ}
    (hPQ : P * Q = 0) (hQ : Q * Q = Q) (hC : C * Q = 0)
    (hD : D * (V * Q) = 0)
    (hf : (N + D) * ((V + C) * (P + Q)) = μ • ((V + C) * (P + Q))) :
    N * (V * Q) = μ • (V * Q) := by
  have eq := congrArg (fun X : Matrix (Fin k) (Fin n) ℝ => X * Q) hf
  change ((N + D) * ((V + C) * (P + Q))) * Q = (μ • ((V + C) * (P + Q))) * Q at eq
  have hmerge : (P+Q)*Q = Q := by rw [Matrix.add_mul, hPQ, hQ, zero_add]
  have hnext : (V+C)*Q = V*Q := by rw [Matrix.add_mul, hC, add_zero]
  rw [Matrix.mul_assoc, Matrix.mul_assoc (V+C), hmerge, hnext, Matrix.add_mul, hD, add_zero,
      Matrix.smul_mul, Matrix.mul_assoc, hmerge, hnext] at eq
  exact eq

/-- The input support of a frozen block follows from the ODE contact
equalities. At t=0 this uses right continuity, since a one-sided minimum
alone would give only a sign for the derivative. -/
theorem input_support_of_floor
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (B : Matrix (Fin k) (Fin n) ℝ) {μ : ℝ} (hτ : τ ≠ 0) (hμ : 0 < μ)
    (hA : (A - μ • 1).PosSemidef) (hfix : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u)
    (hfloor : ∀ t ≥ 0, (M t - μ • 1).PosSemidef)
    (hGram : ∀ t ≥ 0, (W t * (W t)ᵀ - μ^2 • 1).PosSemidef)
    (hMB : ∀ t ≥ 0, M t * B = μ • B) :
    ∀ t ≥ 0, P * ((W t)ᵀ * B) = (W t)ᵀ * B := by
  have h : EqOn (fun t => P * ((W t)ᵀ * B)) (fun t => (W t)ᵀ * B) (Ioi 0) := by
    intro t ht
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simp only [← Matrix.mulVec_mulVec]
    apply hfix
    have hcontact := HebbianFloorContact.pinning_of_solution_contact sol hτ hμ hA hfloor
      ht (B *ᵥ x) (by rw [Matrix.mulVec_mulVec]; change (M t * B) *ᵥ x = _;
                      rw [hMB t (le_of_lt ht), Matrix.smul_mulVec]) (hGram t (le_of_lt ht))
    exact hcontact.1
  have hW : ContinuousOn W (Ici 0) := fun t ht => (sol t ht).2.1.continuousWithinAt
  have hclosed := h.of_subset_closure (t := Ici 0) (by fun_prop) (by fun_prop)
    Ioi_subset_Ici_self (by rw [closure_Ioi])
  exact fun t ht => hclosed ht

/-- Raising a frozen block of the actual ODE to a higher input eigenvalue.
The active block B may be singular and the projection may have any rank. -/
theorem raised_solution
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (B : Matrix (Fin k) (Fin n) ℝ) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hs : Pᵀ = P) (hi : P * P = P) (hB : ∀ t ≥ 0, W t * P = B)
    (hMB : ∀ t ≥ 0, M t * B = μ • B) (hp : ∀ t ≥ 0, P * ((W t)ᵀ * B) = (W t)ᵀ * B)
    (hc : (B * Bᵀ) * B = (μ^2) • B) :
    IsSolution τ (A + δ • P) (fun t => Matrix.of.symm (W t + (δ/μ) • B))
      (fun t => Matrix.of.symm (M t + δ • HebbianRaiseSector.outputProjection μ B)) := by
  have field (t : ℝ) (ht : 0 ≤ t) := HebbianRaiseSector.raised_fields A τ (sol t ht).1
    hμ (hB t ht) hs hi (hMB t ht) (hp t ht) hc δ hδ
  exact shifted_solution sol _ _ (fun t ht => HebbianRaiseSector.raised_posDef (sol t ht).1 δ hδ)
    (fun t ht => (field t ht).1) (fun t ht => (field t ht).2)

/-- Removing the raised part of a pinned merged block pins its untouched
sector with the original feedback. The hypotheses are the support
identities of the old frozen block, without any inverse on that block. -/
theorem recover_next_pin_of_raised {V B : Matrix (Fin k) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {μ ν δ : ℝ}
    (hPQ : P * Q = 0) (hQ : Q * Q = Q) (hs : Pᵀ = P)
    (hB : V*P = B) (hp : P * (Vᵀ * B) = Vᵀ * B)
    (hf : (N + δ • HebbianRaiseSector.outputProjection μ B) *
      ((V + (δ/μ) • B) * (P + Q)) = ν • ((V + (δ/μ) • B) * (P + Q))) :
    N * (V * Q) = ν • (V * Q) := by
  apply recover_next_pin hPQ hQ _ _ hf
  · rw [Matrix.smul_mul, ← hB, Matrix.mul_assoc, hPQ, Matrix.mul_zero, smul_zero]
  · have hBT : (Bᵀ * V) * P = Bᵀ * V := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hs] using
        congrArg Matrix.transpose hp
    have hzero : Bᵀ * (V * Q) = 0 := by
      rw [← Matrix.mul_assoc, ← hBT, Matrix.mul_assoc, hPQ, Matrix.mul_zero]
    rw [Matrix.smul_mul, HebbianRaiseSector.outputProjection, Matrix.smul_mul,
      Matrix.mul_assoc, hzero, Matrix.mul_zero, smul_zero, smul_zero]

#print axioms input_support_of_floor
#print axioms raised_solution
#print axioms recover_next_pin_of_raised
#print axioms shifted_solution
#print axioms shifted_solution_of_frozen
#print axioms recover_next_frozen
#print axioms recover_next_pin

end HebbianShiftedSolution
