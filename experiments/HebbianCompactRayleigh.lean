import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace HebbianCompactRayleigh

open Matrix Set

variable {k : ℕ}

private def unitVectors (k : ℕ) : Set (Fin k → ℝ) := {v | v ⬝ᵥ v = 1}

private theorem compact_unitVectors : IsCompact (unitVectors k) := by
  apply (isCompact_Icc (a := fun _ : Fin k => (-1 : ℝ)) (b := fun _ => (1 : ℝ))).of_isClosed_subset
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · intro v hv
    have he : ∑ j, v j * v j = 1 := hv
    have hb (i : Fin k) : v i * v i ≤ 1 := he ▸ Finset.single_le_sum
      (f := fun j : Fin k => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact ⟨fun i => by nlinarith [hb i, sq_nonneg (v i + 1)],
      fun i => by nlinarith [hb i, sq_nonneg (v i - 1)]⟩

private theorem nonempty_unitVectors (hk : 0 < k) : (unitVectors k).Nonempty := by
  refine ⟨Pi.single (⟨0,hk⟩ : Fin k) 1, ?_⟩
  change (Pi.single _ (1 : ℝ)) ⬝ᵥ (Pi.single _ 1) = 1
  simp

private theorem extend_unit_bounds (N : Matrix (Fin k) (Fin k) ℝ) (hN : N.PosDef)
    {a b : ℝ} (hh : ∀ v ∈ unitVectors k, a ≤ v ⬝ᵥ (N *ᵥ v) ∧ v ⬝ᵥ (N *ᵥ v) ≤ b) :
    (N - a • 1).PosSemidef ∧ (b • 1 - N).PosSemidef := by
  have bound (v : Fin k → ℝ) :
      a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v) ∧ v ⬝ᵥ (N *ᵥ v) ≤ b * (v ⬝ᵥ v) := by
    by_cases hz : v = 0
    · simp [hz]
    have hp : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial, Matrix.one_mulVec] using
        (PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hz
    let s := Real.sqrt (v ⬝ᵥ v)
    have hs : 0 < s := Real.sqrt_pos.mpr hp
    have hsq : s * s = v ⬝ᵥ v := Real.mul_self_sqrt hp.le
    have hu : s⁻¹ • v ∈ unitVectors k := by
      change (s⁻¹ • v) ⬝ᵥ (s⁻¹ • v) = 1
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hsq]
      field_simp
    have hb := hh _ hu
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hb
    rw [← hsq]
    constructor
    · have h := mul_le_mul_of_nonneg_left hb.1 (mul_pos hs hs).le
      field_simp [hs.ne'] at h
      nlinarith only [h]
    · have h := mul_le_mul_of_nonneg_left hb.2 (mul_pos hs hs).le
      field_simp [hs.ne'] at h
      nlinarith only [h]
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (hN.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
    intro v
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using (bound v).1
  · apply PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_one.smul (by exact star_trivial _)).sub hN.isHermitian)
    intro v
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using (bound v).2

/-- Attained global spectral bounds for any continuous SPD matrix family on a nonempty compact
set. Both extrema are witnessed by an eigenvector of Euclidean length one. -/
theorem compact_extrema {X : Type*} [TopologicalSpace X] {K : Set X}
    {M : X → Matrix (Fin k) (Fin k) ℝ} (hk : 0 < k) (hK : IsCompact K)
    (hne : K.Nonempty) (hM : ContinuousOn M K) (hpd : ∀ x ∈ K, (M x).PosDef) :
    ∃ m h : ℝ, 0 < m ∧ (∀ x ∈ K, (M x - m • 1).PosSemidef ∧ (h • 1 - M x).PosSemidef) ∧
      (∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = m • v) ∧
      (∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = h • v) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M' : K → Matrix (Fin k) (Fin k) ℝ := fun x => M x
  have hM' : Continuous M' := continuousOn_iff_continuous_domRestrict.mp hM
  let T := (univ : Set K) ×ˢ unitVectors k
  let q : K × (Fin k → ℝ) → ℝ := fun p => p.2 ⬝ᵥ (M' p.1 *ᵥ p.2)
  have hT : IsCompact T := isCompact_univ.prod compact_unitVectors
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨u,hu⟩ := nonempty_unitVectors hk
  have hneT : T.Nonempty := ⟨(⟨x₀,hx₀⟩,u), mem_univ _, hu⟩
  have hq : Continuous q := continuous_snd.dotProduct ((hM'.comp continuous_fst).matrix_mulVec continuous_snd)
  obtain ⟨l,hl,hmin⟩ := hT.exists_isMinOn hneT hq.continuousOn
  obtain ⟨r,hr,hmax⟩ := hT.exists_isMaxOn hneT hq.continuousOn
  have hunitl : l.2 ⬝ᵥ l.2 = 1 := hl.2
  have hunitr : r.2 ⬝ᵥ r.2 = 1 := hr.2
  have hl0 : l.2 ≠ 0 := by intro hz; simp [hz] at hunitl
  have hpos : 0 < q l := by
    simpa only [q, M', star_trivial] using (hpd l.1 l.1.property).dotProduct_mulVec_pos hl0
  have hb (x : X) (hx : x ∈ K) :
      (M x - q l • 1).PosSemidef ∧ (q r • 1 - M x).PosSemidef := by
    apply extend_unit_bounds _ (hpd x hx)
    intro v hv
    have ht : ((⟨x,hx⟩ : K),v) ∈ T := ⟨mem_univ _,hv⟩
    exact ⟨isMinOn_iff.mp hmin _ ht, isMaxOn_iff.mp hmax _ ht⟩
  refine ⟨q l,q r,hpos,hb,⟨l.1,l.1.property,l.2,hunitl,?_⟩,⟨r.1,r.1.property,r.2,hunitr,?_⟩⟩
  · have hz : star l.2 ⬝ᵥ ((M l.1 - q l • 1) *ᵥ l.2) = 0 := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hunitl, mul_one, q, M', sub_self]
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using
      (((hb l.1 l.1.property).1.dotProduct_mulVec_zero_iff l.2).mp hz)
  · have hz : star r.2 ⬝ᵥ ((q r • 1 - M r.1) *ᵥ r.2) = 0 := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hunitr, mul_one, q, M', sub_self]
    exact (sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      using (((hb r.1 r.1.property).2.dotProduct_mulVec_zero_iff r.2).mp hz))).symm

end HebbianCompactRayleigh
