import HebbianOrderedSplitting

/-! Trace estimates for movement of the persistent feedback spectral projectors.
The two projectors may have arbitrarily repeated eigenvalues inside either cluster. -/

namespace HebbianSpectralMotion

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

variable {k n : ℕ}
private abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

/-- Two equal-rank orthogonal projections have a squared Frobenius distance
equal to twice the trace of either off-diagonal compression. -/
theorem projection_distance {P R : Sq k} (hP : P*P=P) (hR : R*R=R) (ht : P.trace=R.trace) :
    ((P-R)*(P-R)).trace = 2*((1-R)*P*(1-R)).trace := by
  have hQ : (1-R)*(1-R)=1-R := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hR, sub_self, sub_zero]
  have hcycle : ((1-R)*P*(1-R)).trace = ((1-R)*P).trace := by
    rw [Matrix.trace_mul_cycle, hQ]
  rw [hcycle, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP, hR,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_mul_comm R P, ht]
  ring

/-- A lower bound on the earlier large directions and upper bound on the later
small directions control the change of the entire spectral projection. -/
theorem projection_motion {P R X Y : Sq k} {u a d : ℝ}
    (hu : 0 ≤ u) (hP : P*P=P) (hR : R*R=R) (hRs : Rᵀ=R) (ht : P.trace=R.trace)
    (hX : (X-a • P).PosSemidef) (hmove : (Y-u • X).PosSemidef)
    (hY : (d • (1-R) - (1-R)*Y*(1-R)).PosSemidef) :
    (u*a)*((P-R)*(P-R)).trace ≤ 2*d*(1-R).trace := by
  let Q : Sq k := 1-R
  have hQt : Qᴴ=Q := by simp [Q,Matrix.conjTranspose_eq_transpose_of_trivial,hRs]
  have hc (B : Sq k) (hp : B.PosSemidef) : 0 ≤ (Q*B*Q).trace := by
    have ht' := (hp.mul_mul_conjTranspose_same Q).trace_nonneg
    rwa [hQt] at ht'
  have hx := hc _ hX
  have hy := hc _ hmove
  have hz := hY.trace_nonneg
  change 0 ≤ (d • Q - Q*Y*Q).trace at hz
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at hx hy hz
  rw [projection_distance hP hR ht]
  change u*a*(2*(Q*P*Q).trace) ≤ 2*d*Q.trace
  nlinarith only [mul_nonneg hu hx,hy,hz]

/-- The original feedback field transports its Loewner lower bound between
any two nonnegative times. -/
theorem physical_transport {τ s t : ℝ} (hτ : 0 < τ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hs : 0 ≤ s) (hst : s ≤ t) :
    (Matrix.of (M t)-Real.exp (-(t-s)/τ) • Matrix.of (M s)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(sol t (hs.trans hst)).1.isHermitian.sub ((sol s hs).1.isHermitian.smul (IsSelfAdjoint.all _)), ?_⟩
  intro v
  have h := HebbianGlobalBounds.M_exp_lower_bound hτ hA
    (HebbianEigenvolumePersistence.shifted_solution sol hs) v (sub_nonneg.mpr hst)
  rw [add_zero,add_sub_cancel] at h
  simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg] using h

/-- An exponentially small oscillation on all forward unit intervals implies a
single limit at arbitrary real times. No continuity hypothesis on f is needed. -/
theorem limit_of_unit_windows {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    (f : ℝ → E) {T C : ℝ}
    (h : ∀ s ≥ T, ∀ t ≥ s, t ≤ s+1 → dist (f s) (f t) ≤ C*Real.exp (-s)) :
    ∃ p, Tendsto f atTop (𝓝 p) := by
  let g (n : ℕ) := f (T+n)
  let q := Real.exp (-1)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hstep (n : ℕ) : dist (g n) (g (n+1)) ≤ (C*Real.exp (-T))*q^n := by
    have hn : T ≤ T+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hh := h (T+n) hn ((T+n)+1) (by linarith) le_rfl
    have he : Real.exp (-(T+n)) = Real.exp (-T)*q^n := by
      rw [show -(T+(n:ℝ)) = -T + n*(-1) by ring, Real.exp_add, Real.exp_nat_mul]
    simpa only [g, Nat.cast_add, Nat.cast_one, ← add_assoc, he, mul_assoc] using hh
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (C*Real.exp (-T)) hq hstep)
  let idx (t : ℝ) := ⌊t-T⌋₊
  have hi : Tendsto idx atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_atTop.2 (fun x => eventually_atTop.2 ⟨x+T,fun y hxy => by linarith⟩) : Tendsto (fun t : ℝ => t-T) atTop atTop)
  have hg : Tendsto (fun t => g (idx t)) atTop (𝓝 p) := hp.comp hi
  refine ⟨p,hg.congr_dist ?_⟩
  have htI : Tendsto (fun t => T+(idx t:ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hi)
  have hl : Tendsto (fun t => C*Real.exp (-(T+(idx t:ℝ)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htI)).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ => dist_nonneg
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ha : (idx t:ℝ) ≤ t-T := Nat.floor_le (sub_nonneg.mpr ht)
    have hb : t-T < (idx t:ℝ)+1 := Nat.lt_floor_add_one _
    exact h _ (le_add_of_nonneg_right (Nat.cast_nonneg _)) _ (by linarith) (by linarith)

#print axioms limit_of_unit_windows
#print axioms projection_motion
#print axioms physical_transport

end HebbianSpectralMotion
