import HebbianVarianceWitness
import HebbianCertifiedSaddles

namespace HebbianPersistenceEntry

open Matrix Set Filter MeasureTheory ClaudeHebbianEndgame HebbianVarianceWitness
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- A finite-state test, open in the original weights. -/
def positiveScore (τ : ℝ) (z : HebbianPhysicalPath.State k n) : Prop :=
  ∀ v : Fin k → ℝ, v ⬝ᵥ v = 1 → 0 < score τ (Matrix.of z.1) (Matrix.of z.2) v

theorem isOpen_positiveScore : IsOpen {z : HebbianPhysicalPath.State k n | positiveScore τ z} := by
  let U := {v : Fin k → ℝ | v ⬝ᵥ v = 1}
  have hU : IsCompact U := by
    apply (isCompact_Icc (a := fun _ : Fin k => (-1:ℝ)) (b := fun _ => (1:ℝ))).of_isClosed_subset
    · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
    · intro v hv
      have he : ∑ j, v j * v j = 1 := hv
      have hb (i : Fin k) : v i * v i ≤ 1 := he ▸ Finset.single_le_sum
        (f := fun j : Fin k => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      exact ⟨fun i => by nlinarith [hb i, sq_nonneg (v i + 1)],
        fun i => by nlinarith [hb i, sq_nonneg (v i - 1)]⟩
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  apply hU.eventually_forall_of_forall_eventually
  intro v hv
  let f := fun p : HebbianPhysicalPath.State k n × (Fin k → ℝ) =>
    score τ (Matrix.of p.1.1) (Matrix.of p.1.2) p.2
  have hf : Continuous f := by unfold f score HebbianGlobalBounds.defect; fun_prop
  exact hf.continuousAt.eventually (lt_mem_nhds (hz v hv))

private theorem positive_at_equilibrium (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (z : HebbianPhysicalPath.State k n) (hp : (Matrix.of z.2).PosDef)
    (hw : rhsW A (Matrix.of z.1) (Matrix.of z.2) = 0)
    (hm : rhsM τ A (Matrix.of z.1) (Matrix.of z.2) = 0) : positiveScore τ z := by
  let B := Matrix.of z.1
  let N := Matrix.of z.2
  have h := OMA.HebbianLemmas.hebbian_coupling_identity τ hτ.ne' A B N hp
  have gram : B * Bᵀ = N*N := by
    change rhsW A B N = 0 at hw
    change rhsM τ A B N = 0 at hm
    rw [hm,hw] at h
    simpa only [Matrix.zero_mul, smul_zero, add_zero, sub_eq_zero] using h.symm
  intro v hv
  have hv' : v ≠ 0 := by rintro rfl; simp at hv
  have hpos := hp.dotProduct_mulVec_pos hv'
  have hsq := (hp.posSemidef.pow 2).dotProduct_mulVec_nonneg v
  simp only [star_trivial, pow_two] at hpos hsq
  change 0 < v ⬝ᵥ ((B*Bᵀ - (2*τ) • (N*N)) *ᵥ v) + 2*τ*(v ⬝ᵥ (N *ᵥ v))^2
  rw [gram, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hc : 0 ≤ 1-2*τ := by linarith
  nlinarith only [mul_nonneg hc hsq, mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hτ)
    (sq_pos_of_pos hpos)]

private theorem hasFloor_of_tail {ℓ : ℝ} (hτ : 0 < τ) (hℓ : 0 < ℓ)
    (sol : IsSolution τ A W M) (hf : HebbianClosedPersistence.TailFloor τ ℓ M) : HasFloor M := by
  obtain ⟨T,hT,hr⟩ := hf
  let b := 2*τ*ℓ*(1-Real.exp (-1))
  have hb : 0 < b := mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨b,hb,T+τ,by linarith,?_⟩
  intro t ht
  have ht' : T ≤ t := by linarith
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((sol t (hT.trans ht')).1.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
  intro v
  have he : Real.exp (-(t-T)/τ) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hτ).mpr (by linarith))
  have hb' : b ≤ 2*τ*ℓ*(1-Real.exp (-(t-T)/τ)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
    (mul_le_mul_of_nonneg_right hb' hn).trans (hr t ht' v)

/-- Convergence to any positive equilibrium forces entry, including equilibria
whose row space is nonprincipal. -/
theorem integer_entry_of_limit (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {z : HebbianPhysicalPath.State k n} (hlim : Tendsto (fun t => (W t,M t)) atTop (𝓝 z))
    (hp : (Matrix.of z.2).PosDef) (hw : rhsW A (Matrix.of z.1) (Matrix.of z.2) = 0)
    (hm : rhsM τ A (Matrix.of z.1) (Matrix.of z.2) = 0) :
    ∃ m : ℕ, positiveScore τ (W m,M m) := by
  have hh := hlim.eventually (isOpen_positiveScore.mem_nhds
    (positive_at_equilibrium hτ hhalf z hp hw hm))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hh
  obtain ⟨m,hm⟩ := exists_nat_ge T
  exact ⟨m,hT m hm⟩

/-- Persistence is exactly finite entry at an integer time into an explicitly
defined open set. This equivalence holds trajectory by trajectory. -/
theorem floor_iff_integer_entry (hk : 0 < k) (hn : 0 < n) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) :
    HasFloor M ↔ ∃ m : ℕ, positiveScore τ (W m,M m) := by
  constructor
  · intro hf
    obtain ⟨K,hK,hpd,htail⟩ := HebbianCertifiedInterior.floor_to_compact hA hτ hhalf sol hf
    obtain ⟨z,hlim,hp,hw,hm⟩ := HebbianCompactPointLimit.compact_interior_point_limit
      hk hn hA hτ hhalf sol hK hpd htail
    exact integer_entry_of_limit hτ hhalf hlim hp hw hm
  · rintro ⟨m,hm⟩
    obtain ⟨ℓ,hℓ,hAlo⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
    apply hasFloor_of_tail hτ hℓ sol
    by_contra hbad
    obtain ⟨v,hv,hall⟩ := fixed_variance_witness hk hτ hhalf hA sol hℓ hAlo hbad
    exact (not_lt_of_ge (hall m (Nat.cast_nonneg _))) (hm v hv)

/-- Failure is witnessed by a single unit vector that works at every time.
In particular the witness is independent of the sequence of observation times. -/
theorem failure_iff_fixed_direction (hk : 0 < k) (hn : 0 < n) (hτ : 0 < τ)
    (hhalf : τ ≤ 1/2) (hA : A.PosDef) (sol : IsSolution τ A W M) :
    ¬ HasFloor M ↔ ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧
      ∀ t ≥ (0:ℝ), score τ (Matrix.of (W t)) (Matrix.of (M t)) v ≤ 0 := by
  constructor
  · intro hbad
    obtain ⟨ℓ,hℓ,hAlo⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
    exact fixed_variance_witness hk hτ hhalf hA sol hℓ hAlo
      (fun hf => hbad (hasFloor_of_tail hτ hℓ sol hf))
  · rintro ⟨v,hv,hall⟩ hf
    obtain ⟨m,hm⟩ := (floor_iff_integer_entry hk hn hτ hhalf hA sol).mp hf
    exact (not_lt_of_ge (hall m (Nat.cast_nonneg _))) (hm v hv)

/-- Initial states admitting a forward solution that misses the open set at
every nonnegative integer time, in the original upper-triangular coordinates. -/
def nonentry (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Set (Init k n) :=
  {x | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
    IsSolution τ A W M ∧ W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧
      ∀ m : ℕ, ¬ positiveScore τ (W m,M m)}

/-- Initial data admitting a solution outside the entry set at the specified
observation time. -/
def missAt (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Set (Init k n) :=
  {x | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
    IsSolution τ A W M ∧ W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧
      ¬ positiveScore τ (W m,M m)}

theorem missAt_antitone (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef) :
    Antitone (missAt (k:=k) τ A) := by
  intro m n hmn x hx
  obtain ⟨W,M,sol,hw,hm,hn⟩ := hx
  refine ⟨W,M,sol,hw,hm,fun hgood => hn ?_⟩
  intro v hv
  have hm0 : (m : ℝ) ∈ Ici (0:ℝ) := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hn0 : (n : ℝ) ∈ Ici (0:ℝ) := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h := weighted_score_monotone hτ hhalf hA sol hv hm0 hn0 (Nat.cast_le.mpr hmn)
  exact pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) (hgood v hv)).trans_le h)
    (Real.exp_pos _).le

/-- Single-time outer measure estimates on a countable cover suffice to prove
nullity. The sets of trajectories need no measurability assumption. -/
theorem null_nonentry_of_layer_limits (K : ℕ → Set (Init k n))
    (hcover : nonentry τ A ⊆ ⋃ j, K j)
    (hlim : ∀ j, Tendsto (fun m => volume (K j ∩ missAt τ A m)) atTop (𝓝 0)) :
    volume (nonentry (k:=k) τ A) = 0 := by
  have hsub (m : ℕ) : nonentry (k:=k) τ A ⊆ missAt τ A m := by
    rintro x ⟨W,M,sol,hw,hm,hmiss⟩
    exact ⟨W,M,sol,hw,hm,hmiss m⟩
  have hzero (j : ℕ) : volume (K j ∩ nonentry τ A) = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hlim j)
      (Eventually.of_forall fun m => measure_mono (inter_subset_inter_right _ (hsub m)))
  apply measure_mono_null _ (measure_iUnion_null hzero)
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hx)
  exact mem_iUnion.mpr ⟨j,hj,hx⟩

/-- An equivalent measure-theoretic formulation of the full official problem.
It asks only for zero outer measure of the explicitly specified nonentry set. -/
theorem main_iff_null_nonentry :
    (type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main) ↔
    ∀ n k : ℕ, 1 ≤ k → k < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
      ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
      ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → volume (nonentry (k:=k) τ A) = 0 := by
  constructor
  · intro main n k hk hkn A hA c hdim τ hτ hhalf
    obtain ⟨Z,hZ,good⟩ := main n k hk hkn A hA c hdim τ hτ hhalf
    apply measure_mono_null _ hZ
    intro x hx
    by_contra hxZ
    obtain ⟨W,M,sol,hW,hM,hmiss⟩ := hx
    have hpd : (symOf x.2).PosDef := hM ▸ (sol 0 le_rfl).1
    obtain ⟨w,m,hlim,hp,hw,hm,_,_⟩ := good x.1 x.2 hxZ hpd W M sol hW hM
    obtain ⟨i,hi⟩ := integer_entry_of_limit (z:=(w,m)) hτ hhalf hlim hp hw hm
    exact hmiss i hi
  · intro hnull
    apply HebbianCertifiedSaddles.main_of_persistence
    intro n k hk hkn A hA c hdim τ hτ hhalf
    refine ⟨nonentry τ A,hnull n k hk hkn A hA c hdim τ hτ hhalf,?_⟩
    intro W₀ u hx _ W M sol hw hm
    apply (floor_iff_integer_entry hk (lt_trans hk hkn) hτ hhalf hA sol).mpr
    by_contra hmiss
    exact hx ⟨W,M,sol,hw,hm,fun i hi => hmiss ⟨i,hi⟩⟩

#print axioms isOpen_positiveScore
#print axioms floor_iff_integer_entry
#print axioms failure_iff_fixed_direction
#print axioms missAt_antitone
#print axioms null_nonentry_of_layer_limits
#print axioms main_iff_null_nonentry

end HebbianPersistenceEntry
