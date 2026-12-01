import HebbianFlatPrincipalClusters

namespace HebbianRankOneLimit

open Matrix Set Filter MeasureTheory HebbianPhysicalPath
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology MatrixOrder

private theorem equal_or_neg_of_row_span {n : ℕ} {P Q : Matrix (Fin 1) (Fin n) ℝ}
    (hP : P * Pᵀ = 1) (hQ : Q * Qᵀ = 1)
    (h : Submodule.span ℝ (range fun i => P i) = Submodule.span ℝ (range fun i => Q i)) :
    P = Q ∨ P = -Q := by
  have hmem : P 0 ∈ Submodule.span ℝ (range fun i => Q i) :=
    h ▸ Submodule.subset_span (mem_range_self (0 : Fin 1))
  have hrange : range (fun i => Q i) = {Q 0} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      rw [Subsingleton.elim i 0]
      rfl
    · rintro rfl
      exact mem_range_self 0
  rw [hrange] at hmem
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hmem
  have he : P = a • Q := by
    ext i j
    rw [Subsingleton.elim i 0]
    exact (congrFun ha j).symm
  have hnorm : (a*a) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    simpa only [he,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hQ] using hP
  have ha2 : a*a = 1 := by simpa using congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ => X 0 0) hnorm
  rcases mul_self_eq_one_iff.mp ha2 with h|h
  · left; simpa [h] using he
  · right; simpa [h] using he

/-- Full single-point principal convergence for one output, given the
normalized top eigenvector and its spectral cap. -/
theorem ae_rank_one_limit {n : ℕ} (hn : 0 < n) {τ μ c : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hμ : 0 < μ) (hc : c < μ) (hcap : (μ • 1-A).PosSemidef)
    (hdim : Module.finrank ℝ (topSpace A c) = 1)
    {E : Matrix (Fin n) (Fin 1) ℝ} (hE : A * E = μ • E) (hIso : Eᵀ * E = 1) :
    ∀ᵐ x : (Fin 1 → Fin n → ℝ) × (UT 1 → ℝ),
      ∀ (W : ℝ → Fin 1 → Fin n → ℝ) (M : ℝ → Fin 1 → Fin 1 → ℝ),
        IsSolution τ A W M → W 0 = x.1 →
        ∃ z : State 1 n, Tendsto (fun t => (W t,M t)) atTop (𝓝 z) ∧
          let N := Matrix.of z.2
          let B := Matrix.of z.1
          let F := N⁻¹ * B
          N = μ • 1 ∧ N.PosDef ∧ rhsW A B N = 0 ∧ rhsM τ A B N = 0 ∧ F * Fᵀ = 1 ∧
            Submodule.span ℝ (Set.range fun i => F i) = topSpace A c := by
  classical
  filter_upwards [HebbianPersistentInterior.ae_eigenvolume_interior hτ hhalf hA hμ hE hIso,
    HebbianFlatPrincipalClusters.ae_feedback_and_principal_clusters (by decide) hn hτ hhalf hA
      hμ hc hcap hdim hE hIso] with x hcompact hflat
  intro W M sol hW
  obtain ⟨K,hK,_,hstay⟩ := hcompact W M sol hW
  let f (t : ℝ) : State 1 n := (W t,M t)
  let D := {z | MapClusterPt z atTop f}
  have hcont : ContinuousOn f (Ici 0) := fun t ht =>
    (sol t ht).2.1.continuousWithinAt.prodMk (sol t ht).2.2.continuousWithinAt
  have hconn : IsConnected D := HebbianEquilibriumCluster.connected_physical_clusters hcont hK hstay
  obtain ⟨p,hp⟩ := hconn.nonempty
  have hclass := (hflat W M sol hW).2
  obtain ⟨hNp,hpd,_,_,hFp,hSp⟩ := hclass p hp
  let N := Matrix.of p.2
  have hd := (Matrix.isUnit_iff_isUnit_det N).mp hpd.isUnit
  have hpair (z : State 1 n) (hz : z ∈ D) : z = p ∨ z = (-p.1,p.2) := by
    obtain ⟨hNz,_,_,_,hFz,hSz⟩ := hclass z hz
    have hm : Matrix.of z.2 = N := hNz.trans hNp.symm
    rw [hm] at hFz hSz
    have hh := equal_or_neg_of_row_span hFz hFp (hSz.trans hSp.symm)
    rcases hh with he|he
    · change N⁻¹ * Matrix.of z.1 = N⁻¹ * Matrix.of p.1 at he
      have he' := congrArg (fun X : Matrix (Fin 1) (Fin n) ℝ => N * X) he
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv N hd, Matrix.one_mul] at he'
      exact Or.inl (Prod.ext he' hm)
    · change N⁻¹ * Matrix.of z.1 = -(N⁻¹ * Matrix.of p.1) at he
      have he' := congrArg (fun X : Matrix (Fin 1) (Fin n) ℝ => N * X) he
      simp only [Matrix.mul_neg,← Matrix.mul_assoc,Matrix.mul_nonsing_inv N hd,Matrix.one_mul] at he'
      exact Or.inr (Prod.ext he' hm)
  have hfin : D.Finite :=
    (Set.toFinite ({p,(-p.1,p.2)} : Set (State 1 n))).subset (fun z hz => by
      rcases hpair z hz with rfl|rfl <;> simp)
  let _ := hfin.fintype
  obtain ⟨q,hq⟩ := HebbianEquilibriumCluster.connected_cluster_one_family hconn
    (fun i : D => ({i.val} : Set (State 1 n))) (fun _ => isClosed_singleton)
    (fun a b hab => Set.disjoint_singleton.mpr (fun he => hab (Subtype.ext he)))
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,rfl⟩)
  exact ⟨q,hK.tendsto_nhds_of_unique_mapClusterPt hstay (fun z _ hz => hq hz),hclass q q.property⟩

end HebbianRankOneLimit
