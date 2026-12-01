import HebbianBoundaryUnstable
import HebbianContinuousTrapping
import HebbianPhysicalPullback

/-!
# Boundary chart local trapping null-set theorem for mixed-rank equilibria

For `0 < τ < 1 / 2`, at a mixed-rank boundary equilibrium `(X_*, B_*, P_*)` with
`0 < q` collapsing rows and `r < n` active rows:
1. We completely real-diagonalize `HebbianBoundaryUnstable.fastBlock τ A Π P_*`
   in the rank-one eigenbasis `vecMulVec u_i v_j`, showing all `q * (n - r) ≥ 1`
   modes on `ker Π` are strictly positive and all `q * r` modes on `im Π` are
   strictly negative.
2. We prove the general boundary-chart local trapping null-set theorem on
   `ChartSpace r q n` for any strictly differentiable vector field whose
   linearization vanishes on base coordinates and equals `fastBlock` on fast
   coordinates.
3. Using the smooth Cayley frame section `Q(z) = Q₀ (I + K(z))(I - K(z))⁻¹`
   and explicit Sylvester inversion, we construct the smooth fast-time vector
   field `fastField` and the globally `C¹` reconstruction map `chartToPhys`
   into `HebbianPhysicalPullback.State (r + q) n`, verify `HasStrictFDerivAt`
   of `fastField` at the boundary equilibrium, and prove that the local
   forward-trapped set and its physical image on `{d > 0}` have Lebesgue
   measure zero.
-/

namespace HebbianBoundaryChartTrap

open Matrix Set MeasureTheory Filter TopologicalSpace
open HebbianBoundaryUnstable HebbianContinuousTrapping HebbianPhysicalPullback
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology NNReal RealInnerProductSpace

section ChartCoordinates

/-- Upper-triangular indices excluding the `(0, 0)` diagonal entry, parametrizing
symmetric `q × q` matrices of fixed trace. -/
abbrev TraceFreeUT (q : ℕ) : Type := {p : UT q // ¬ (p.1.1.1 = 0 ∧ p.1.2.1 = 0)}

/-- Fill a trace-free upper-triangular vector to a trace-zero symmetric entry map. -/
def fillTraceZero {q : ℕ} (u : TraceFreeUT q → ℝ) : UT q → ℝ := fun p =>
  if h : p.1.1.1 = 0 ∧ p.1.2.1 = 0 then
    - ∑ i : Fin q, if hi : i.1 = 0 then 0 else u ⟨⟨(i, i), le_rfl⟩, by simp [hi]⟩
  else
    u ⟨p, h⟩

/-- Fill a trace-free upper-triangular vector to a trace-one symmetric entry map. -/
def fillTraceOne {q : ℕ} (u : TraceFreeUT q → ℝ) : UT q → ℝ := fun p =>
  if h : p.1.1.1 = 0 ∧ p.1.2.1 = 0 then
    1 - ∑ i : Fin q, if hi : i.1 = 0 then 0 else u ⟨⟨(i, i), le_rfl⟩, by simp [hi]⟩
  else
    u ⟨p, h⟩

/-- Extract the trace-free upper-triangular entries of a `q × q` matrix. -/
def upperTraceFree {q : ℕ} (Y : Matrix (Fin q) (Fin q) ℝ) (p : TraceFreeUT q) : ℝ :=
  Y p.1.1.1 p.1.1.2

/-- Slow/base coordinate space `(z, X, B, P_free, d)`. -/
abbrev ChartBase (r q n : ℕ) : Type :=
  (Fin q → Fin r → ℝ) × (Fin r → Fin n → ℝ) × (UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ

/-- Full mixed-rank boundary chart coordinate space `(base, f)`. -/
abbrev ChartSpace (r q n : ℕ) : Type :=
  ChartBase r q n × (Fin q → Fin n → ℝ)

/-- Forward-trapped initial points in the chart space for a vector field `F`. -/
def chartTrapped {r q n : ℕ} (F : ChartSpace r q n → ChartSpace r q n)
    (S : Set (ChartSpace r q n)) : Set (ChartSpace r q n) :=
  {x | ∃ γ : ℝ → ChartSpace r q n, γ 0 = x ∧ ∀ t ≥ 0,
    γ t ∈ S ∧ HasDerivWithinAt γ (F (γ t)) (Ici 0) t}

theorem trace_symOf_fillTraceZero {q : ℕ} (hq : 0 < q) (u : TraceFreeUT q → ℝ) :
    (symOf (fillTraceZero u)).trace = 0 := by
  let i0 : Fin q := ⟨0, hq⟩
  change ∑ i : Fin q, symOf (fillTraceZero u) i i = 0
  have hdiag : ∀ i : Fin q, symOf (fillTraceZero u) i i = fillTraceZero u ⟨(i, i), le_rfl⟩ := by
    intro i
    simp [symOf]
  simp_rw [hdiag]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h0 : fillTraceZero u ⟨(i0, i0), le_rfl⟩ =
      - ∑ i : Fin q, if hi : i.1 = 0 then 0 else u ⟨⟨(i, i), le_rfl⟩, by simp [hi]⟩ := by
    simp [fillTraceZero, i0]
  have hrest : ∑ i ∈ Finset.univ.erase i0, fillTraceZero u ⟨(i, i), le_rfl⟩ =
      ∑ i : Fin q, if hi : i.1 = 0 then 0 else u ⟨⟨(i, i), le_rfl⟩, by simp [hi]⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hzero : (if hi : i0.1 = 0 then (0 : ℝ) else u ⟨⟨(i0, i0), le_rfl⟩, by simp [hi]⟩) = 0 := by
      simp [i0]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i.1 ≠ 0 := by
      intro hz
      exact (Finset.mem_erase.mp hi).1 (Fin.ext hz)
    simp [fillTraceZero, hne]
  rw [h0, hrest, neg_add_cancel]

theorem trace_symOf_fillTraceOne {q : ℕ} (hq : 0 < q) (u : TraceFreeUT q → ℝ) :
    (symOf (fillTraceOne u)).trace = 1 := by
  let i0 : Fin q := ⟨0, hq⟩
  change ∑ i : Fin q, symOf (fillTraceOne u) i i = 1
  have hdiag : ∀ i : Fin q, symOf (fillTraceOne u) i i = fillTraceOne u ⟨(i, i), le_rfl⟩ := by
    intro i
    simp [symOf]
  simp_rw [hdiag]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h0 : fillTraceOne u ⟨(i0, i0), le_rfl⟩ =
      1 - ∑ i : Fin q, if hi : i.1 = 0 then 0 else u ⟨⟨(i, i), le_rfl⟩, by simp [hi]⟩ := by
    simp [fillTraceOne, i0]
  have hrest : ∑ i ∈ Finset.univ.erase i0, fillTraceOne u ⟨(i, i), le_rfl⟩ =
      ∑ i : Fin q, if hi : i.1 = 0 then 0 else u ⟨⟨(i, i), le_rfl⟩, by simp [hi]⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hzero : (if hi : i0.1 = 0 then (0 : ℝ) else u ⟨⟨(i0, i0), le_rfl⟩, by simp [hi]⟩) = 0 := by
      simp [i0]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i.1 ≠ 0 := by
      intro hz
      exact (Finset.mem_erase.mp hi).1 (Fin.ext hz)
    simp [fillTraceOne, hne]
  rw [h0, hrest]
  ring

theorem symOf_fillTraceOne_upperTraceFree {q : ℕ} (hq : 0 < q)
    {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.IsHermitian) (htr : P.trace = 1) :
    symOf (fillTraceOne (upperTraceFree P)) = P := by
  let i0 : Fin q := ⟨0, hq⟩
  ext i j
  by_cases hij : i ≤ j
  · simp only [symOf, Matrix.of_apply, hij, reduceDIte, fillTraceOne]
    by_cases h0 : i.1 = 0 ∧ j.1 = 0
    · rw [dif_pos h0]
      have hi : i = i0 := Fin.ext h0.1
      have hj : j = i0 := Fin.ext h0.2
      subst hi hj
      have htr' : P i0 i0 + ∑ l ∈ Finset.univ.erase i0, P l l = 1 := by
        have hsum : ∑ l : Fin q, P l l = 1 := htr
        rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
      have hsum2 : (∑ l : Fin q, if hl : l.1 = 0 then (0 : ℝ) else
          upperTraceFree P ⟨⟨(l, l), le_rfl⟩, by simp [hl]⟩) =
          ∑ l ∈ Finset.univ.erase i0, P l l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hz : (if hl : i0.1 = 0 then (0 : ℝ) else
            upperTraceFree P ⟨⟨(i0, i0), le_rfl⟩, by simp [hl]⟩) = 0 := by
          simp [i0]
        rw [hz, zero_add]
        apply Finset.sum_congr rfl
        intro l hl
        have hne : l.1 ≠ 0 := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
        simp [upperTraceFree, hne]
      rw [hsum2]
      linarith
    · rw [dif_neg h0]
      rfl
  · have hji : j ≤ i := (le_total i j).resolve_left hij
    have hne : ¬ (j.1 = 0 ∧ i.1 = 0) := by
      rintro ⟨hj, hi⟩
      apply hij
      exact le_of_eq (Fin.ext (hi.trans hj.symm))
    simp only [symOf, Matrix.of_apply, hij, reduceDIte, fillTraceOne, hne, upperTraceFree]
    exact congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hP).eq i) j

theorem upperTraceFree_symOf_fillTraceOne {q : ℕ} (u : TraceFreeUT q → ℝ) :
    upperTraceFree (symOf (fillTraceOne u)) = u := by
  ext p
  simp [upperTraceFree, symOf, p.1.2, fillTraceOne, p.2]

private theorem haar_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν] :
    μ ≪ ν :=
  Measure.absolutelyContinuous_isAddHaarMeasure μ ν

private theorem null_lipschitz_image_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (ν : Measure F) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {S : Set E} (hS : μ S = 0) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f S) :
    ν (f '' S) = 0 := by
  let HE := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) (X := E)
  let HF := Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) (X := F)
  have hHE : HE S = 0 := (Measure.absolutelyContinuous_isAddHaarMeasure HE μ) hS
  have hHE' : Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) (X := E) S = 0 := by
    rwa [← hdim]
  apply Measure.absolutelyContinuous_isAddHaarMeasure ν HF
  exact le_antisymm
    ((hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ F : ℝ)) (by positivity)).trans
      (by change _ * Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) (X := E) S ≤ 0
          rw [hHE', mul_zero]))
    bot_le

private theorem isAddHaarMeasure_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure F)] :
    Measure.IsAddHaarMeasure (volume : Measure (E × F)) :=
  Measure.prod.instIsAddHaarMeasure _ _

private theorem chartBase_borelSpace {r q n : ℕ} : BorelSpace (ChartBase r q n) := by
  have _ : BorelSpace (Fin q → Fin r → ℝ) := inferInstance
  have _ : BorelSpace (Fin r → Fin n → ℝ) := inferInstance
  have _ : BorelSpace (UT r → ℝ) := inferInstance
  have _ : BorelSpace (TraceFreeUT q → ℝ) := inferInstance
  have _ : BorelSpace ((TraceFreeUT q → ℝ) × ℝ) := inferInstance
  have _ : BorelSpace ((UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ) := inferInstance
  have _ : BorelSpace ((Fin r → Fin n → ℝ) × (UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ) := inferInstance
  exact inferInstance

private theorem chartSpace_borelSpace {r q n : ℕ} : BorelSpace (ChartSpace r q n) := by
  have _ : BorelSpace (ChartBase r q n) := chartBase_borelSpace
  have _ : BorelSpace (Fin q → Fin n → ℝ) := inferInstance
  exact inferInstance

theorem chart_volume_haar {r q n : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ChartSpace r q n)) := by
  have _ : BorelSpace (Fin q → Fin r → ℝ) := inferInstance
  have _ : BorelSpace (Fin r → Fin n → ℝ) := inferInstance
  have _ : BorelSpace (UT r → ℝ) := inferInstance
  have _ : BorelSpace (TraceFreeUT q → ℝ) := inferInstance
  have _ : BorelSpace (Fin q → Fin n → ℝ) := inferInstance
  have _ : BorelSpace ((TraceFreeUT q → ℝ) × ℝ) := inferInstance
  have _ : BorelSpace ((UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ) := inferInstance
  have _ : BorelSpace ((Fin r → Fin n → ℝ) × (UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ) := inferInstance
  have _ : BorelSpace (ChartBase r q n) := chartBase_borelSpace
  have _ : Measure.IsAddHaarMeasure (volume : Measure (Fin q → Fin r → ℝ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin q => (volume : Measure (Fin r → ℝ)))
  have _ : Measure.IsAddHaarMeasure (volume : Measure (Fin r → Fin n → ℝ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin r => (volume : Measure (Fin n → ℝ)))
  have _ : Measure.IsAddHaarMeasure (volume : Measure (UT r → ℝ)) :=
    isAddHaarMeasure_volume_pi (UT r)
  have _ : Measure.IsAddHaarMeasure (volume : Measure (TraceFreeUT q → ℝ)) :=
    isAddHaarMeasure_volume_pi (TraceFreeUT q)
  have _ : Measure.IsAddHaarMeasure (volume : Measure (Fin q → Fin n → ℝ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin q => (volume : Measure (Fin n → ℝ)))
  have _ : Measure.IsAddHaarMeasure (volume : Measure ((TraceFreeUT q → ℝ) × ℝ)) :=
    isAddHaarMeasure_prod
  have _ : Measure.IsAddHaarMeasure (volume : Measure ((UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ)) :=
    isAddHaarMeasure_prod
  have _ : Measure.IsAddHaarMeasure
      (volume : Measure ((Fin r → Fin n → ℝ) × (UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ)) :=
    isAddHaarMeasure_prod
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ChartBase r q n)) :=
    isAddHaarMeasure_prod
  exact isAddHaarMeasure_prod

private def utSplitEquiv (r q : ℕ) : UT (r + q) ≃ UT r ⊕ UT q ⊕ (Fin q × Fin r) where
  toFun p :=
    if h1 : p.1.2.1 < r then
      Sum.inl ⟨(⟨p.1.1.1, lt_of_le_of_lt p.2 h1⟩, ⟨p.1.2.1, h1⟩), p.2⟩
    else if h2 : r ≤ p.1.1.1 then
      Sum.inr (Sum.inl ⟨(⟨p.1.1.1 - r, by omega⟩, ⟨p.1.2.1 - r, by omega⟩), by
        change p.1.1.1 - r ≤ p.1.2.1 - r
        exact Nat.sub_le_sub_right p.2 r⟩)
    else
      Sum.inr (Sum.inr (⟨p.1.2.1 - r, by omega⟩, ⟨p.1.1.1, by omega⟩))
  invFun s :=
    match s with
    | Sum.inl p => ⟨(⟨p.1.1.1, by omega⟩, ⟨p.1.2.1, by omega⟩), p.2⟩
    | Sum.inr (Sum.inl p) => ⟨(⟨r + p.1.1.1, by omega⟩, ⟨r + p.1.2.1, by omega⟩), by
        change r + p.1.1.1 ≤ r + p.1.2.1
        exact Nat.add_le_add_left p.2 r⟩
    | Sum.inr (Sum.inr p) => ⟨(⟨p.2.1, by omega⟩, ⟨r + p.1.1, by omega⟩), by
        change p.2.1 ≤ r + p.1.1
        omega⟩
  left_inv p := by
    by_cases h1 : p.1.2.1 < r
    · simp only [h1, reduceDIte]
    · by_cases h2 : r ≤ p.1.1.1
      · simp only [h1, h2, reduceDIte]
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, reduceDIte]
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp; omega)
  right_inv s := by
    rcases s with p | p | p
    · have h1 : p.1.2.1 < r := p.1.2.2
      simp only [h1, reduceDIte]
    · have h1 : ¬ (r + p.1.2.1 < r) := by omega
      have h2 : r ≤ r + p.1.1.1 := by omega
      simp only [h1, h2, reduceDIte]
      congr 1; congr 1
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    · have h1 : ¬ (r + p.1.1 < r) := by omega
      have h2 : ¬ (r ≤ p.2.1) := by omega
      simp only [h1, h2, reduceDIte]
      congr 1; congr 1
      apply Prod.ext
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext rfl

private theorem card_traceFreeUT_add_one {q : ℕ} (hq : 0 < q) :
    Fintype.card (TraceFreeUT q) + 1 = Fintype.card (UT q) := by
  let p0 : UT q := ⟨(⟨0, hq⟩, ⟨0, hq⟩), le_rfl⟩
  have heq : TraceFreeUT q ≃ {p : UT q // p ≠ p0} :=
    Equiv.subtypeEquivRight fun p => by
      constructor
      · intro h hp
        apply h
        rw [hp]
        exact ⟨rfl, rfl⟩
      · intro h ⟨h1, h2⟩
        apply h
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> assumption
  have h1 : Fintype.card {p : UT q // p = p0} = 1 := Fintype.card_unique
  have hcompl : Fintype.card {p : UT q // p ≠ p0} = Fintype.card (UT q) - 1 := by
    rw [← h1]
    exact Fintype.card_subtype_compl (fun p : UT q => p = p0)
  rw [Fintype.card_congr heq, hcompl]
  have hpos : 0 < Fintype.card (UT q) := Fintype.card_pos_iff.mpr ⟨p0⟩
  omega

theorem chartSpace_finrank_eq_state {r q n : ℕ} (hq : 0 < q) :
    Module.finrank ℝ (ChartSpace r q n) =
      Module.finrank ℝ (HebbianPhysicalPullback.State (r + q) n) := by
  have hcardUT : Fintype.card (UT (r + q)) =
      Fintype.card (UT r) + Fintype.card (UT q) + q * r := by
    rw [Fintype.card_congr (utSplitEquiv r q)]
    simp [Fintype.card_sum, Fintype.card_prod, Nat.add_assoc]
  have htf := card_traceFreeUT_add_one hq
  simp only [ChartSpace, ChartBase, HebbianPhysicalPullback.State,
    Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin]
  have hrq : (r + q) * n = r * n + q * n := Nat.add_mul r q n
  omega

end ChartCoordinates

section FastBlockDiagonalization

variable {q n : ℕ}

/-- The symmetric right-multiplication factor `2 A - τ⁻¹ A Π` in `fastBlock`. -/
noncomputable def rightFactor (τ : ℝ) (A proj : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • A - τ⁻¹ • (A * proj)

theorem rightFactor_isHermitian {τ : ℝ} {A proj : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hs : proj.IsHermitian) (hc : Commute A proj) :
    (rightFactor τ A proj).IsHermitian := by
  have hAp : (A * proj).IsHermitian := (hA.commute_iff hs).mp hc
  rw [rightFactor, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, star_trivial, star_trivial, hA.eq, hAp.eq]

private theorem hermitian_conj_eigenvectorUnitary {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ * M *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal hM.eigenvalues := by
  let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary
  have hMU : M * U = U * Matrix.diagonal hM.eigenvalues := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hcol : M *ᵥ U.col j = hM.eigenvalues j • U.col j := hM.mulVec_eigenvectorBasis j
    have hi := congrFun hcol i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  have hstar : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc Uᵀ * M * U = Uᵀ * (M * U) := Matrix.mul_assoc _ _ _
    _ = Uᵀ * (U * Matrix.diagonal hM.eigenvalues) := by rw [hMU]
    _ = (Uᵀ * U) * Matrix.diagonal hM.eigenvalues := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.diagonal hM.eigenvalues := by rw [hstar, Matrix.one_mul]

/-- Every eigenvector of `2 A - τ⁻¹ A Π` (for `0 < τ < 1 / 2`) lies purely in
`im Π` (with strictly negative eigenvalue) or purely in `ker Π` (with strictly
positive eigenvalue). -/
theorem rightFactor_eigenvalue_sign {τ : ℝ} {A proj : Matrix (Fin n) (Fin n) ℝ}
    (hτ0 : 0 < τ) (hτ : τ < 1 / 2) (hA : A.PosDef)
    (hs : proj.IsHermitian) (hi : proj * proj = proj) (hc : Commute A proj)
    (j : Fin n) :
    let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
    (hR.eigenvalues j < 0 ∧ proj *ᵥ (hR.eigenvectorBasis j) = hR.eigenvectorBasis j) ∨
    (0 < hR.eigenvalues j ∧ proj *ᵥ (hR.eigenvectorBasis j) = 0) := by
  let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
  let R := rightFactor τ A proj
  let μ := hR.eigenvalues j
  let v : Fin n → ℝ := hR.eigenvectorBasis j
  have hvne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hR.eigenvectorBasis.orthonormal.ne_zero j)
  have hRv : R *ᵥ v = μ • v := hR.mulVec_eigenvectorBasis j
  have hτinv : 2 < τ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hτ0]
    linarith
  have hprojR : proj * R = ((2 : ℝ) - τ⁻¹) • (A * proj) := by
    dsimp only [R, rightFactor]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← hc.eq, Matrix.mul_assoc A proj proj, hi, sub_smul]
  have hkerR : (1 - proj) * R = (2 : ℝ) • (A * (1 - proj)) := by
    dsimp only [R, rightFactor]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc proj A proj, ← hc.eq, Matrix.mul_assoc A proj proj, hi,
      Matrix.mul_sub, Matrix.mul_one, smul_sub]
    abel
  let vim := proj *ᵥ v
  let vker := (1 - proj) *ᵥ v
  have hsplit : vim + vker = v := by
    dsimp only [vim, vker]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hneg_of_im : vim ≠ 0 → μ < 0 := by
    intro hne
    have h1 : μ • vim = ((2 : ℝ) - τ⁻¹) • (A *ᵥ vim) := by
      calc μ • vim = proj *ᵥ (μ • v) := (Matrix.mulVec_smul proj μ v).symm
        _ = proj *ᵥ (R *ᵥ v) := by rw [hRv]
        _ = (proj * R) *ᵥ v := Matrix.mulVec_mulVec _ _ _
        _ = (((2 : ℝ) - τ⁻¹) • (A * proj)) *ᵥ v := by rw [hprojR]
        _ = ((2 : ℝ) - τ⁻¹) • (A *ᵥ vim) := by
            rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hposA : 0 < vim ⬝ᵥ (A *ᵥ vim) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hne
    have hposV : 0 < vim ⬝ᵥ vim := by
      simpa only [star_trivial, Matrix.one_mulVec] using
        (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).dotProduct_mulVec_pos hne
    have hdot : μ * (vim ⬝ᵥ vim) = ((2 : ℝ) - τ⁻¹) * (vim ⬝ᵥ (A *ᵥ vim)) := by
      have h := congrArg (fun w => vim ⬝ᵥ w) h1
      simpa only [dotProduct_smul, smul_eq_mul] using h
    have hneg : μ * (vim ⬝ᵥ vim) < 0 := by
      rw [hdot]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hτinv) hposA
    nlinarith
  have hpos_of_ker : vker ≠ 0 → 0 < μ := by
    intro hne
    have h1 : μ • vker = (2 : ℝ) • (A *ᵥ vker) := by
      calc μ • vker = (1 - proj) *ᵥ (μ • v) := (Matrix.mulVec_smul (1 - proj) μ v).symm
        _ = (1 - proj) *ᵥ (R *ᵥ v) := by rw [hRv]
        _ = ((1 - proj) * R) *ᵥ v := Matrix.mulVec_mulVec _ _ _
        _ = ((2 : ℝ) • (A * (1 - proj))) *ᵥ v := by rw [hkerR]
        _ = (2 : ℝ) • (A *ᵥ vker) := by
            rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hposA : 0 < vker ⬝ᵥ (A *ᵥ vker) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hne
    have hposV : 0 < vker ⬝ᵥ vker := by
      simpa only [star_trivial, Matrix.one_mulVec] using
        (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).dotProduct_mulVec_pos hne
    have hdot : μ * (vker ⬝ᵥ vker) = 2 * (vker ⬝ᵥ (A *ᵥ vker)) := by
      have h := congrArg (fun w => vker ⬝ᵥ w) h1
      simpa only [dotProduct_smul, smul_eq_mul] using h
    have hpos : 0 < μ * (vker ⬝ᵥ vker) := by
      rw [hdot]
      exact mul_pos zero_lt_two hposA
    nlinarith
  by_cases him : vim = 0
  · have hker : vker ≠ 0 := by
      intro hk
      apply hvne
      rw [← hsplit, him, hk, add_zero]
    exact Or.inr ⟨hpos_of_ker hker, him⟩
  · have hker : vker = 0 := by
      by_contra hkne
      linarith [hneg_of_im him, hpos_of_ker hkne]
    have hfix : vim = v := by
      rw [← hsplit, hker, add_zero]
    exact Or.inl ⟨hneg_of_im him, hfix⟩

/-- The number of strictly positive eigenvalues of `2 A - τ⁻¹ A Π` is `n - rank Π`. -/
theorem rightFactor_pos_card {τ : ℝ} {A proj : Matrix (Fin n) (Fin n) ℝ}
    (hτ0 : 0 < τ) (hτ : τ < 1 / 2) (hA : A.PosDef)
    (hs : proj.IsHermitian) (hi : proj * proj = proj) (hc : Commute A proj) :
    let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
    Fintype.card {j : Fin n // 0 < hR.eigenvalues j} = n - proj.rank := by
  classical
  let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    hR.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  have hb_apply : ∀ j : Fin n, b j = (hR.eigenvectorBasis j : Fin n → ℝ) := fun _ => rfl
  have hsign := rightFactor_eigenvalue_sign hτ0 hτ hA hs hi hc
  let Sneg : Set (Fin n) := {j | hR.eigenvalues j < 0}
  have hrange : LinearMap.range proj.mulVecLin = Submodule.span ℝ (b '' Sneg) := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.span_le]
      rintro w ⟨u, ⟨j, rfl⟩, rfl⟩
      rcases hsign j with ⟨hneg, hfix⟩ | ⟨_, hzero⟩
      · have hw : proj.mulVecLin (b j) = b j := by
          simpa only [Matrix.mulVecLin_apply, hb_apply] using hfix
        rw [hw]
        exact Submodule.subset_span ⟨j, hneg, rfl⟩
      · have hw : proj.mulVecLin (b j) = 0 := by
          simpa only [Matrix.mulVecLin_apply, hb_apply] using hzero
        rw [hw]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro w ⟨j, hj, rfl⟩
      rcases hsign j with ⟨_, hfix⟩ | ⟨hpos, _⟩
      · exact ⟨b j, by simpa only [Matrix.mulVecLin_apply, hb_apply] using hfix⟩
      · exfalso
        exact not_lt.mpr hpos.le hj
  have hrank : proj.rank = Fintype.card {j : Fin n // hR.eigenvalues j < 0} := by
    rw [Matrix.rank, hrange]
    have hli : LinearIndependent ℝ (fun j : {j : Fin n // hR.eigenvalues j < 0} => b j.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    have hset : Set.range (fun j : {j : Fin n // hR.eigenvalues j < 0} => b j.1) = b '' Sneg := by
      ext w
      simp [Sneg]
    rw [← hset, finrank_span_eq_card hli]
  have hcompl : Fintype.card {j : Fin n // 0 < hR.eigenvalues j} =
      Fintype.card {j : Fin n // ¬ hR.eigenvalues j < 0} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro j
    rcases hsign j with ⟨hneg, _⟩ | ⟨hpos, _⟩
    · simp [hneg, not_lt.mpr hneg.le]
    · simp [hpos, not_lt.mpr hpos.le]
  dsimp only
  rw [hcompl, Fintype.card_subtype_compl, Fintype.card_fin, hrank]

/-- Explicit orthogonal-conjugation linear equivalence diagonalizing `fastBlock`. -/
noncomputable def fastDiagEquiv {τ : ℝ} {A proj : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosDef) (hA : A.IsHermitian)
    (hs : proj.IsHermitian) (hc : Commute A proj) :
    Matrix (Fin q) (Fin n) ℝ ≃ₗ[ℝ] (Fin q × Fin n → ℝ) :=
  let hR := rightFactor_isHermitian (τ := τ) hA hs hc
  let U : Matrix (Fin q) (Fin q) ℝ := hP.inv.isHermitian.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := hR.eigenvectorUnitary
  have hU1 : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hP.inv.isHermitian.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hP.inv.isHermitian.eigenvectorUnitary
  have hV1 : V * Vᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hR.eigenvectorUnitary
  have hV2 : Vᵀ * V = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hR.eigenvectorUnitary
  { toFun := fun Z p => (Uᵀ * Z * V) p.1 p.2
    invFun := fun c => U * Matrix.of (fun i j => c (i, j)) * Vᵀ
    left_inv := fun Z => by
      dsimp only
      have hof : Matrix.of (fun i j => (Uᵀ * Z * V) i j) = Uᵀ * Z * V := rfl
      rw [hof]
      calc U * (Uᵀ * Z * V) * Vᵀ = (U * Uᵀ) * Z * (V * Vᵀ) := by simp [Matrix.mul_assoc]
        _ = Z := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun c => by
      funext p
      have hmat : Uᵀ * (U * Matrix.of (fun i j => c (i, j)) * Vᵀ) * V =
          Matrix.of (fun i j => c (i, j)) := by
        calc Uᵀ * (U * Matrix.of (fun i j => c (i, j)) * Vᵀ) * V
            = (Uᵀ * U) * Matrix.of (fun i j => c (i, j)) * (Vᵀ * V) := by simp [Matrix.mul_assoc]
          _ = Matrix.of (fun i j => c (i, j)) := by rw [hU2, hV2, Matrix.one_mul, Matrix.mul_one]
      exact congrFun (congrFun hmat p.1) p.2
    map_add' := fun X Y => by
      funext p
      simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun r X => by
      funext p
      simp [Matrix.mul_smul, Matrix.smul_mul] }

theorem fastDiagEquiv_fastBlock {τ : ℝ} {A proj : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosDef) (hA : A.IsHermitian)
    (hs : proj.IsHermitian) (hc : Commute A proj)
    (Z : Matrix (Fin q) (Fin n) ℝ) (p : Fin q × Fin n) :
    let hR := rightFactor_isHermitian (τ := τ) hA hs hc
    fastDiagEquiv (τ := τ) hP hA hs hc (fastBlock τ A proj P Z) p =
      (hP.inv.isHermitian.eigenvalues p.1 * hR.eigenvalues p.2) *
        fastDiagEquiv (τ := τ) hP hA hs hc Z p := by
  let hR := rightFactor_isHermitian (τ := τ) hA hs hc
  let U : Matrix (Fin q) (Fin q) ℝ := hP.inv.isHermitian.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := hR.eigenvectorUnitary
  have hU1 : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hP.inv.isHermitian.eigenvectorUnitary
  have hV1 : V * Vᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hR.eigenvectorUnitary
  have hdiagP : Uᵀ * P⁻¹ * U = Matrix.diagonal hP.inv.isHermitian.eigenvalues :=
    hermitian_conj_eigenvectorUnitary hP.inv.isHermitian
  have hdiagR : Vᵀ * rightFactor τ A proj * V = Matrix.diagonal hR.eigenvalues :=
    hermitian_conj_eigenvectorUnitary hR
  have hmat : Uᵀ * (P⁻¹ * Z * rightFactor τ A proj) * V =
      Matrix.diagonal hP.inv.isHermitian.eigenvalues * (Uᵀ * Z * V) *
        Matrix.diagonal hR.eigenvalues := by
    calc Uᵀ * (P⁻¹ * Z * rightFactor τ A proj) * V
        = Uᵀ * (P⁻¹ * (U * Uᵀ) * Z * (V * Vᵀ) * rightFactor τ A proj) * V := by
          rw [hU1, hV1, Matrix.mul_one, Matrix.mul_one]
      _ = (Uᵀ * P⁻¹ * U) * (Uᵀ * Z * V) * (Vᵀ * rightFactor τ A proj * V) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hP.inv.isHermitian.eigenvalues * (Uᵀ * Z * V) *
            Matrix.diagonal hR.eigenvalues := by rw [hdiagP, hdiagR]
  change (Uᵀ * (P⁻¹ * Z * rightFactor τ A proj) * V) p.1 p.2 =
    (hP.inv.isHermitian.eigenvalues p.1 * hR.eigenvalues p.2) * (Uᵀ * Z * V) p.1 p.2
  rw [hmat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Complete real rank-one eigenbasis of `fastBlock τ A proj P` for `0 < τ < 1 / 2`,
with `q * (n - proj.rank)` strictly positive eigenvalues and all remaining
eigenvalues strictly negative. -/
theorem fastBlock_real_eigenbasis {τ : ℝ} {A proj : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 2)
    (hP : P.PosDef) (hA : A.PosDef) (hs : proj.IsHermitian)
    (hi : proj * proj = proj) (hc : Commute A proj) :
    let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
    let lam : Fin q × Fin n → ℝ := fun p =>
      hP.inv.isHermitian.eigenvalues p.1 * hR.eigenvalues p.2
    ∃ B : Module.Basis (Fin q × Fin n) ℝ (Matrix (Fin q) (Fin n) ℝ),
      (∀ p, B p = vecMulVec (hP.inv.isHermitian.eigenvectorBasis p.1) (hR.eigenvectorBasis p.2)) ∧
      (∀ p, fastBlock τ A proj P (B p) = lam p • B p) ∧
      (∀ p, lam p < 0 ∨ 0 < lam p) ∧
      Fintype.card {p : Fin q × Fin n // 0 < lam p} = q * (n - proj.rank) := by
  classical
  let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
  let lam : Fin q × Fin n → ℝ := fun p =>
    hP.inv.isHermitian.eigenvalues p.1 * hR.eigenvalues p.2
  let e := fastDiagEquiv (τ := τ) hP hA.isHermitian hs hc
  let B : Module.Basis (Fin q × Fin n) ℝ (Matrix (Fin q) (Fin n) ℝ) :=
    Module.Basis.ofEquivFun e
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro p
    have hBp : B p = e.symm (Pi.single p 1) := by
      apply e.injective
      simp [B]
    rw [hBp]
    ext r c
    let U : Matrix (Fin q) (Fin q) ℝ := hP.inv.isHermitian.eigenvectorUnitary
    let V : Matrix (Fin n) (Fin n) ℝ := hR.eigenvectorUnitary
    let s : Fin q × Fin n → ℝ := Pi.single p (1 : ℝ)
    have hcalc : (U * Matrix.of (fun a b => s (a, b)) * Vᵀ) r c = U r p.1 * V c p.2 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single p.2]
      · rw [Finset.sum_eq_single p.1]
        · simp [s, Pi.single_eq_same]
        · intro a _ ha
          have hne : (a, p.2) ≠ p := fun h => ha (congrArg Prod.fst h)
          simp [s, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ p.1) h
      · intro b _ hb
        have hzero : ∀ a : Fin q, U r a * s (a, b) = 0 := by
          intro a
          have hne : (a, b) ≠ p := fun h => hb (congrArg Prod.snd h)
          simp [s, Pi.single_eq_of_ne hne]
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ p.2) h
    exact hcalc
  · intro p
    apply e.injective
    funext q'
    rw [fastDiagEquiv_fastBlock, map_smul, Pi.smul_apply, smul_eq_mul]
    have hBp : e (B p) = Pi.single p 1 := by simp [B]
    rw [hBp]
    by_cases h : q' = p
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · intro p
    have hδ : 0 < hP.inv.isHermitian.eigenvalues p.1 := hP.inv.eigenvalues_pos p.1
    rcases rightFactor_eigenvalue_sign hτ0 hτ hA hs hi hc p.2 with ⟨hneg, _⟩ | ⟨hpos, _⟩
    · exact Or.inl (mul_neg_of_pos_of_neg hδ hneg)
    · exact Or.inr (mul_pos hδ hpos)
  · have heq : {p : Fin q × Fin n // 0 < lam p} ≃
        Fin q × {j : Fin n // 0 < hR.eigenvalues j} :=
      { toFun := fun p => (p.1.1, ⟨p.1.2, by
          have hδ := hP.inv.eigenvalues_pos p.1.1
          exact pos_of_mul_pos_right p.2 hδ.le⟩)
        invFun := fun x => ⟨(x.1, x.2.1), mul_pos (hP.inv.eigenvalues_pos x.1) x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin,
      rightFactor_pos_card hτ0 hτ hA hs hi hc]

/-- Strict hyperbolic split of `fastBlock τ A proj P` into a strictly contracting
sector `Cf` and a nonempty strictly expanding sector `Uf` of dimension
`q * (n - proj.rank) ≥ 1`. -/
theorem fastBlock_strict_split {τ : ℝ} {A proj : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hq : 0 < q) (hτ0 : 0 < τ) (hτ : τ < 1 / 2)
    (hP : P.PosDef) (hA : A.PosDef) (hs : proj.IsHermitian)
    (hi : proj * proj = proj) (hc : Commute A proj) (hr : proj.rank < n) :
    let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
    let lam : Fin q × Fin n → ℝ := fun p =>
      hP.inv.isHermitian.eigenvalues p.1 * hR.eigenvalues p.2
    let Cf := {p : Fin q × Fin n // lam p ≤ 0}
    let Uf := {p : Fin q × Fin n // ¬ lam p ≤ 0}
    Nonempty Uf ∧ Fintype.card Uf = q * (n - proj.rank) ∧
      ∃ (e : (Fin q → Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf)
        (a b : ℝ), 0 < a ∧ 0 < b ∧
        let Lf : EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf →
            EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf :=
          fun z => e (Matrix.of.symm (fastBlock τ A proj P (Matrix.of (e.symm z))))
        (∀ z, ⟪z.1, (Lf z).1⟫ ≤ -a * ‖z.1‖ ^ 2) ∧
        (∀ z, b * ‖z.2‖ ^ 2 ≤ ⟪z.2, (Lf z).2⟫) := by
  classical
  let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
  let lam : Fin q × Fin n → ℝ := fun p =>
    hP.inv.isHermitian.eigenvalues p.1 * hR.eigenvalues p.2
  let Cf := {p : Fin q × Fin n // lam p ≤ 0}
  let Uf := {p : Fin q × Fin n // ¬ lam p ≤ 0}
  obtain ⟨_, _, _, hsign, hcardPos⟩ := fastBlock_real_eigenbasis hτ0 hτ hP hA hs hi hc
  have hcardU : Fintype.card Uf = q * (n - proj.rank) := by
    have heq : Uf ≃ {p : Fin q × Fin n // 0 < lam p} :=
      Equiv.subtypeEquivRight fun _ => not_le
    rw [Fintype.card_congr heq, hcardPos]
  have hcardPos' : 0 < Fintype.card Uf := by
    rw [hcardU]
    exact Nat.mul_pos hq (Nat.sub_pos_of_lt hr)
  have hneU : Nonempty Uf := Fintype.card_pos_iff.mp hcardPos'
  let splitF : (Fin q × Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf :=
    ({ Equiv.piEquivPiSubtypeProd (fun p => lam p ≤ 0) (fun _ => ℝ) with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } :
      (Fin q × Fin n → ℝ) ≃ₗ[ℝ] (Cf → ℝ) × (Uf → ℝ)).trans
      (((WithLp.linearEquiv 2 ℝ _).symm).prodCongr (WithLp.linearEquiv 2 ℝ _).symm)
  let ofEquiv : (Fin q → Fin n → ℝ) ≃ₗ[ℝ] Matrix (Fin q) (Fin n) ℝ :=
    { Matrix.of with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : (Fin q → Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf :=
    (ofEquiv.trans (fastDiagEquiv (τ := τ) hP hA.isHermitian hs hc)).trans splitF
  have hCcoord (z : EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf) (j : Cf) :
      (e (Matrix.of.symm (fastBlock τ A proj P (Matrix.of (e.symm z))))).1 j =
        lam j.1 * z.1 j := by
    have h1 := fastDiagEquiv_fastBlock (τ := τ) hP hA.isHermitian hs hc (Matrix.of (e.symm z)) j.1
    change fastDiagEquiv (τ := τ) hP hA.isHermitian hs hc
        (fastBlock τ A proj P (Matrix.of (e.symm z))) j.1 = lam j.1 * z.1 j
    rw [h1]
    have h2 : fastDiagEquiv (τ := τ) hP hA.isHermitian hs hc (Matrix.of (e.symm z)) j.1 = z.1 j := by
      have hz := congrArg (fun w => w.1 j) (e.apply_symm_apply z)
      exact hz
    rw [h2]
  have hUcoord (z : EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf) (j : Uf) :
      (e (Matrix.of.symm (fastBlock τ A proj P (Matrix.of (e.symm z))))).2 j =
        lam j.1 * z.2 j := by
    have h1 := fastDiagEquiv_fastBlock (τ := τ) hP hA.isHermitian hs hc (Matrix.of (e.symm z)) j.1
    change fastDiagEquiv (τ := τ) hP hA.isHermitian hs hc
        (fastBlock τ A proj P (Matrix.of (e.symm z))) j.1 = lam j.1 * z.2 j
    rw [h1]
    have h2 : fastDiagEquiv (τ := τ) hP hA.isHermitian hs hc (Matrix.of (e.symm z)) j.1 = z.2 j := by
      have hz := congrArg (fun w => w.2 j) (e.apply_symm_apply z)
      exact hz
    rw [h2]
  obtain ⟨u0, _, hminU⟩ := Finset.exists_min_image (Finset.univ : Finset Uf) (fun j => lam j.1)
    (Finset.univ_nonempty_iff.mpr hneU)
  let b := lam u0.1
  have hb : 0 < b := lt_of_not_ge u0.2
  have ha_ex : ∃ a : ℝ, 0 < a ∧ ∀ j : Cf, lam j.1 ≤ -a := by
    by_cases hCne : Nonempty Cf
    · obtain ⟨c0, _, hmaxC⟩ := Finset.exists_max_image (Finset.univ : Finset Cf)
        (fun j => lam j.1) (Finset.univ_nonempty_iff.mpr hCne)
      have hc0neg : lam c0.1 < 0 := by
        rcases hsign c0.1 with hneg | hpos
        · exact hneg
        · exact absurd c0.2 (not_le.mpr hpos)
      refine ⟨-lam c0.1, neg_pos.mpr hc0neg, fun j => ?_⟩
      linarith [hmaxC j (Finset.mem_univ j)]
    · refine ⟨1, zero_lt_one, fun j => (hCne ⟨j⟩).elim⟩
  obtain ⟨a, ha, hmaxC⟩ := ha_ex
  refine ⟨hneU, hcardU, e, a, b, ha, hb, ?_, ?_⟩
  · intro z
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hCcoord, Real.inner_apply]
    nlinarith [mul_le_mul_of_nonneg_right (hmaxC j) (sq_nonneg (z.1 j))]
  · intro z
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hUcoord, Real.inner_apply]
    nlinarith [mul_le_mul_of_nonneg_right (hminU j (Finset.mem_univ j)) (sq_nonneg (z.2 j))]

end FastBlockDiagonalization

section GeneralBoundaryTrap

/-- Finite index type for the slow/base chart coordinates. -/
private abbrev BaseIdx (r q n : ℕ) : Type :=
  (Fin q × Fin r) ⊕ (Fin r × Fin n) ⊕ UT r ⊕ TraceFreeUT q ⊕ Unit

private noncomputable def baseToFunEquiv (r q n : ℕ) :
    ChartBase r q n ≃ₗ[ℝ] (BaseIdx r q n → ℝ) :=
  let e1 : (Fin q → Fin r → ℝ) ≃ₗ[ℝ] (Fin q × Fin r → ℝ) :=
    { Equiv.curry (Fin q) (Fin r) ℝ |>.symm with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e2 : (Fin r → Fin n → ℝ) ≃ₗ[ℝ] (Fin r × Fin n → ℝ) :=
    { Equiv.curry (Fin r) (Fin n) ℝ |>.symm with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e5 : ℝ ≃ₗ[ℝ] (Unit → ℝ) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => by funext u; cases u; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let sumEquiv (α β : Type) : ((α → ℝ) × (β → ℝ)) ≃ₗ[ℝ] (α ⊕ β → ℝ) :=
    { Equiv.sumArrowEquivProdArrow α β ℝ |>.symm with
      map_add' := fun _ _ => by funext x; cases x <;> rfl
      map_smul' := fun _ _ => by funext x; cases x <;> rfl }
  let p45 : ((TraceFreeUT q → ℝ) × ℝ) ≃ₗ[ℝ] (TraceFreeUT q ⊕ Unit → ℝ) :=
    ((LinearEquiv.refl ℝ (TraceFreeUT q → ℝ)).prodCongr e5).trans (sumEquiv _ _)
  let p345 : ((UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ) ≃ₗ[ℝ]
      (UT r ⊕ TraceFreeUT q ⊕ Unit → ℝ) :=
    ((LinearEquiv.refl ℝ (UT r → ℝ)).prodCongr p45).trans (sumEquiv _ _)
  let p2345 : ((Fin r → Fin n → ℝ) × (UT r → ℝ) × (TraceFreeUT q → ℝ) × ℝ) ≃ₗ[ℝ]
      ((Fin r × Fin n) ⊕ UT r ⊕ TraceFreeUT q ⊕ Unit → ℝ) :=
    (e2.prodCongr p345).trans (sumEquiv _ _)
  (e1.prodCongr p2345).trans (sumEquiv _ _)

/-- General boundary-chart local trapping null-set theorem: any strictly
differentiable vector field on `ChartSpace r q n` whose linearization at `p_*`
vanishes on base coordinates and equals `fastBlock τ A proj P_*` on the fast
coordinates has a Lebesgue-null forward-trapped set on an open ball `Metric.ball p_* R`. -/
theorem boundary_chart_local_trapped_null {r q n : ℕ} {τ : ℝ}
    {A proj : Matrix (Fin n) (Fin n) ℝ} {PStar : Matrix (Fin q) (Fin q) ℝ}
    (hq : 0 < q) (hτ0 : 0 < τ) (hτ : τ < 1 / 2)
    (hP : PStar.PosDef) (hA : A.PosDef) (hs : proj.IsHermitian)
    (hi : proj * proj = proj) (hc : Commute A proj) (hr : proj.rank < n)
    {F : ChartSpace r q n → ChartSpace r q n}
    {L : ChartSpace r q n →L[ℝ] ChartSpace r q n} {pStar : ChartSpace r q n}
    (hd : HasStrictFDerivAt F L pStar)
    (hL1 : ∀ v : ChartSpace r q n, (L v).1 = 0)
    (hL2 : ∀ v : ChartSpace r q n,
      (L v).2 = Matrix.of.symm (fastBlock τ A proj PStar (Matrix.of v.2))) :
    ∃ R > 0, volume (chartTrapped F (Metric.ball pStar R)) = 0 := by
  classical
  let hR := rightFactor_isHermitian (τ := τ) hA.isHermitian hs hc
  let lam : Fin q × Fin n → ℝ := fun p =>
    hP.inv.isHermitian.eigenvalues p.1 * hR.eigenvalues p.2
  let Cf := {p : Fin q × Fin n // lam p ≤ 0}
  let Uf := {p : Fin q × Fin n // ¬ lam p ≤ 0}
  obtain ⟨hneU, _, ef, a, b, ha, hb, hCf, hUf⟩ :=
    fastBlock_strict_split hq hτ0 hτ hP hA hs hi hc hr
  let _ : Nonempty Uf := hneU
  let eSum : ((BaseIdx r q n → ℝ) × EuclideanSpace ℝ Cf) ≃ₗ[ℝ]
      EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) :=
    ((LinearEquiv.refl ℝ (BaseIdx r q n → ℝ)).prodCongr (WithLp.linearEquiv 2 ℝ (Cf → ℝ))).trans
      (({ Equiv.sumArrowEquivProdArrow (BaseIdx r q n) Cf ℝ |>.symm with
          map_add' := fun _ _ => by funext x; cases x <;> rfl
          map_smul' := fun _ _ => by funext x; cases x <;> rfl } :
        ((BaseIdx r q n → ℝ) × (Cf → ℝ)) ≃ₗ[ℝ] (BaseIdx r q n ⊕ Cf → ℝ)).trans
        (WithLp.linearEquiv 2 ℝ _).symm)
  let eAssoc : ((BaseIdx r q n → ℝ) × (EuclideanSpace ℝ Cf × EuclideanSpace ℝ Uf)) ≃ₗ[ℝ]
      ((BaseIdx r q n → ℝ) × EuclideanSpace ℝ Cf) × EuclideanSpace ℝ Uf :=
    { toFun := fun x => ((x.1, x.2.1), x.2.2)
      invFun := fun y => (y.1.1, (y.1.2, y.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : ChartSpace r q n ≃L[ℝ]
      EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf :=
    ((((baseToFunEquiv r q n).prodCongr ef).trans eAssoc).trans
      (eSum.prodCongr (LinearEquiv.refl ℝ (EuclideanSpace ℝ Uf)))).toContinuousLinearEquiv
  let Fe (z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) :
      EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf :=
    e (F (e.symm z))
  let D : (EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) →L[ℝ]
      (EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) :=
    e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)
  have hd' : HasStrictFDerivAt Fe D (e pStar) := by
    have hp' : HasStrictFDerivAt F L (e.symm (e pStar)) := by rwa [e.symm_apply_apply]
    exact e.toContinuousLinearMap.hasStrictFDerivAt.comp (e pStar)
      (hp'.comp (e pStar) e.symm.toContinuousLinearMap.hasStrictFDerivAt)
  let projC (z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) :
      EuclideanSpace ℝ Cf :=
    (WithLp.linearEquiv 2 ℝ _).symm (fun j : Cf => z.1 (Sum.inr j))
  have hsymm_snd (z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) :
      (e.symm z).2 = ef.symm (projC z, z.2) := by
    change ef.symm (((WithLp.linearEquiv 2 ℝ _).symm (fun j : Cf => z.1 (Sum.inr j))), z.2) = _
    rfl
  have hD_inl (z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf)
      (i : BaseIdx r q n) : (D z).1 (Sum.inl i) = 0 := by
    change baseToFunEquiv r q n (L (e.symm z)).1 i = 0
    rw [hL1, map_zero]
    rfl
  have hD_inr (z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) (j : Cf) :
      (D z).1 (Sum.inr j) =
        (ef (Matrix.of.symm (fastBlock τ A proj PStar (Matrix.of (ef.symm (projC z, z.2)))))).1 j := by
    change (ef (L (e.symm z)).2).1 j = _
    rw [hL2, hsymm_snd]
  have hD_snd (z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) :
      (D z).2 =
        (ef (Matrix.of.symm (fastBlock τ A proj PStar (Matrix.of (ef.symm (projC z, z.2)))))).2 := by
    change (ef (L (e.symm z)).2).2 = _
    rw [hL2, hsymm_snd]
  have hC : ∀ z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf,
      ⟪z.1, (D z).1⟫ ≤ 0 := by
    intro z
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    have hleft : ∑ i : BaseIdx r q n, ⟪z.1 (Sum.inl i), (D z).1 (Sum.inl i)⟫ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hD_inl, inner_zero_right]
    have hright : ∑ j : Cf, ⟪z.1 (Sum.inr j), (D z).1 (Sum.inr j)⟫ =
        ⟪projC z, (ef (Matrix.of.symm (fastBlock τ A proj PStar
          (Matrix.of (ef.symm (projC z, z.2)))))).1⟫ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [hD_inr]
      rfl
    rw [hleft, zero_add, hright]
    exact (hCf (projC z, z.2)).trans (by nlinarith [sq_nonneg ‖projC z‖])
  have hU : ∀ z : EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf,
      b * ‖z.2‖ ^ 2 ≤ ⟪z.2, (D z).2⟫ := by
    intro z
    rw [hD_snd]
    exact hUf (projC z, z.2)
  let μC : Measure (EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf)) := Measure.addHaar
  obtain ⟨R', hR', hnull⟩ :=
    HebbianContinuousTrapping.local_trapped_null_of_split μC volume hd' hb hC hU
  let V' := Metric.ball (e pStar) R'
  let S := e ⁻¹' V'
  have hSopen : IsOpen S := Metric.isOpen_ball.preimage e.continuous
  have hpS : pStar ∈ S := Metric.mem_ball_self hR'
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hSopen pStar hpS
  refine ⟨R, hR, ?_⟩
  have hsub1 : chartTrapped F (Metric.ball pStar R) ⊆ chartTrapped F S := by
    rintro x ⟨γ, h0, hγ⟩
    exact ⟨γ, h0, fun t ht => ⟨hball (hγ t ht).1, (hγ t ht).2⟩⟩
  have hsub2 : chartTrapped F S ⊆ e ⁻¹' HebbianContinuousTrapping.trapped Fe V' := by
    rintro x ⟨γ, h0, hγ⟩
    refine ⟨fun t => e (γ t), congrArg e h0, ?_⟩
    intro t ht
    have hh := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2
    refine ⟨(hγ t ht).1, ?_⟩
    change HasDerivWithinAt (fun s => e (γ s)) (e (F (e.symm (e (γ t))))) (Ici 0) t
    rw [e.symm_apply_apply]
    exact hh
  have _ : BorelSpace (ChartSpace r q n) := chartSpace_borelSpace
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ChartSpace r q n)) :=
    chart_volume_haar (r := r) (q := q) (n := n)
  have hmap : Measure.IsAddHaarMeasure (Measure.map e (volume : Measure (ChartSpace r q n))) :=
    e.isAddHaarMeasure_map _
  have _ : Measure.IsAddHaarMeasure (μC.prod (volume : Measure (EuclideanSpace ℝ Uf))) :=
    Measure.prod.instIsAddHaarMeasure μC volume
  have hnull' : Measure.map e (volume : Measure (ChartSpace r q n))
      (HebbianContinuousTrapping.trapped Fe V') = 0 :=
    (haar_ac (Measure.map e volume) (μC.prod volume)) hnull
  have he : MeasurableEmbedding
      (e : ChartSpace r q n → EuclideanSpace ℝ (BaseIdx r q n ⊕ Cf) × EuclideanSpace ℝ Uf) :=
    e.toHomeomorph.measurableEmbedding
  have hSnull : volume (chartTrapped F S) = 0 :=
    measure_mono_null hsub2
      ((he.map_apply (volume : Measure (ChartSpace r q n))
        (HebbianContinuousTrapping.trapped Fe V')).symm.trans hnull')
  exact measure_mono_null hsub1 hSnull

end GeneralBoundaryTrap

section CayleyAndSylvester

/-- Block skew-symmetric generator `K(z) = [[0, -zᵀ], [z, 0]]` for the Cayley frame. -/
def skewBlock {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 0 (-zᵀ) z 0

theorem skewBlock_transpose {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ) :
    (skewBlock z)ᵀ = -skewBlock z := by
  ext i j
  cases i <;> cases j <;> simp [skewBlock]

/-- `I - K(z)` is globally invertible for every `z ∈ ℝ^{q × r}`. -/
theorem one_sub_skewBlock_isUnit {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ) :
    IsUnit (1 - skewBlock z) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have hdiff : (1 - skewBlock z) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  let w := u - v
  have hskew : w ⬝ᵥ (skewBlock z *ᵥ w) = 0 := by
    have h1 : w ⬝ᵥ (skewBlock z *ᵥ w) = (w ᵥ* skewBlock z) ⬝ᵥ w :=
      Matrix.dotProduct_mulVec w (skewBlock z) w
    have h2 : w ᵥ* skewBlock z = -(skewBlock z *ᵥ w) := by
      rw [← Matrix.mulVec_transpose, skewBlock_transpose, Matrix.neg_mulVec]
    have h3 : (-(skewBlock z *ᵥ w)) ⬝ᵥ w = -(w ⬝ᵥ (skewBlock z *ᵥ w)) := by
      rw [neg_dotProduct, dotProduct_comm]
    rw [h2, h3] at h1
    linarith
  have hnorm : w ⬝ᵥ w = 0 := by
    have hdot := congrArg (fun x => w ⬝ᵥ x) hdiff
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_zero, hskew, sub_zero] at hdot
    exact hdot
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial, Matrix.one_mulVec] using
        (Matrix.PosDef.one : (1 : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ).PosDef).dotProduct_mulVec_pos hne
    linarith
  exact sub_eq_zero.mp hw0

/-- Smooth global orthogonal Cayley section `Q(z) = (I + K(z))(I - K(z))⁻¹`. -/
noncomputable def cayleyBlock {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ :=
  (1 + skewBlock z) * (1 - skewBlock z)⁻¹

theorem cayleyBlock_orthogonal {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ) :
    (cayleyBlock z)ᵀ * cayleyBlock z = 1 ∧ cayleyBlock z * (cayleyBlock z)ᵀ = 1 := by
  let K := skewBlock z
  have hKT : Kᵀ = -K := skewBlock_transpose z
  have huSub : IsUnit (1 - K) := one_sub_skewBlock_isUnit z
  have hdetSub : IsUnit (1 - K).det := (Matrix.isUnit_iff_isUnit_det _).mp huSub
  have hTsub : (1 - K)ᵀ = 1 + K := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hKT, sub_neg_eq_add]
  have hTadd : (1 + K)ᵀ = 1 - K := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hKT, sub_eq_add_neg]
  have hdetAdd : IsUnit (1 + K).det := by
    rw [← hTsub, Matrix.det_transpose]
    exact hdetSub
  have hcomm : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by
    noncomm_ring
  have hinvT : ((1 - K)⁻¹)ᵀ = (1 + K)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hTsub]
  have hQcomm : (1 + K) * (1 - K)⁻¹ = (1 - K)⁻¹ * (1 + K) := by
    calc (1 + K) * (1 - K)⁻¹
        = (1 - K)⁻¹ * ((1 - K) * (1 + K)) * (1 - K)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetSub, Matrix.one_mul]
      _ = (1 - K)⁻¹ * ((1 + K) * (1 - K)) * (1 - K)⁻¹ := by rw [hcomm]
      _ = (1 - K)⁻¹ * (1 + K) := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetSub, Matrix.mul_one]
  have hQT : (cayleyBlock z)ᵀ = (1 + K)⁻¹ * (1 - K) := by
    dsimp only [cayleyBlock, K]
    rw [Matrix.transpose_mul, hinvT, hTadd]
  constructor
  · rw [hQT]
    dsimp only [cayleyBlock, K]
    calc (1 + K)⁻¹ * (1 - K) * ((1 + K) * (1 - K)⁻¹)
        = (1 + K)⁻¹ * ((1 - K) * (1 + K)) * (1 - K)⁻¹ := by simp [Matrix.mul_assoc]
      _ = (1 + K)⁻¹ * ((1 + K) * (1 - K)) * (1 - K)⁻¹ := by rw [hcomm]
      _ = ((1 + K)⁻¹ * (1 + K)) * ((1 - K) * (1 - K)⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdetAdd, Matrix.mul_nonsing_inv _ hdetSub, Matrix.one_mul]
  · rw [hQT]
    dsimp only [cayleyBlock, K]
    rw [hQcomm]
    calc (1 - K)⁻¹ * (1 + K) * ((1 + K)⁻¹ * (1 - K))
        = (1 - K)⁻¹ * ((1 + K) * (1 + K)⁻¹) * (1 - K) := by simp [Matrix.mul_assoc]
      _ = (1 - K)⁻¹ * (1 - K) := by rw [Matrix.mul_nonsing_inv _ hdetAdd, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hdetSub

/-- Matrix of the linear map `h ↦ h + z hᵀ z` arising from the off-diagonal block
of `Q(z)ᵀ DQ(z)[h]`. Equals `1` at `z = 0`. -/
def cayleyDiffMat {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ :=
  Matrix.of fun p a => (if p = a then (1 : ℝ) else 0) + z p.1 a.2 * z a.1 p.2

theorem cayleyDiffMat_zero {r q : ℕ} :
    cayleyDiffMat (0 : Matrix (Fin q) (Fin r) ℝ) = 1 := by
  ext p a
  simp [cayleyDiffMat, Matrix.one_apply]

/-- Linear inverse `U ↦ G_z(U)` solving `(Q(z)ᵀ DQ(z)[h])_{21} = Uᵀ` near `z = 0`. -/
noncomputable def cayleyG {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin q) (Fin r) ℝ :=
  let rhs : Matrix (Fin q) (Fin r) ℝ :=
    ((1 : ℝ) / 2) • ((1 + z * zᵀ) * Uᵀ * (1 + zᵀ * z))
  Matrix.of fun i j => ((cayleyDiffMat z)⁻¹ *ᵥ (fun p : Fin q × Fin r => rhs p.1 p.2)) (i, j)

/-- Top-left skew frame rotation `K_r(z, U) = (Q(z)ᵀ DQ(z)[G_z(U)])_{11}`. -/
noncomputable def cayleyKr {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let h := cayleyG z U
  (2 : ℝ) • ((1 + zᵀ * z)⁻¹ * (zᵀ * h - hᵀ * z) * (1 + zᵀ * z)⁻¹)

/-- Bottom-right skew frame rotation `K_q(z, U) = (Q(z)ᵀ DQ(z)[G_z(U)])_{22}`. -/
noncomputable def cayleyKq {r q : ℕ} (z : Matrix (Fin q) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  let h := cayleyG z U
  (2 : ℝ) • ((1 + z * zᵀ)⁻¹ * (z * hᵀ - h * zᵀ) * (1 + z * zᵀ)⁻¹)

/-- Matrix representation of the Sylvester operator `U ↦ B U - U D`. -/
def sylvesterMat {r q : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (D : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ :=
  Matrix.of fun p a =>
    (if p.2 = a.2 then B p.1 a.1 else 0) - (if p.1 = a.1 then D a.2 p.2 else 0)

theorem sylvesterMat_zero_mul {r q : ℕ} (B C : Matrix (Fin r) (Fin r) ℝ) :
    sylvesterMat (q := q) B 0 * sylvesterMat (q := q) C 0 = sylvesterMat (q := q) (B * C) 0 := by
  ext p a
  simp only [Matrix.mul_apply, sylvesterMat, Matrix.of_apply, Matrix.zero_apply, ite_self, sub_zero]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin r,
      ∑ y : Fin q, (if p.2 = y then B p.1 x else 0) * (if y = a.2 then C x a.1 else 0) =
        if p.2 = a.2 then B p.1 x * C x a.1 else 0 := by
    intro x
    rw [Finset.sum_eq_single p.2]
    · by_cases h : p.2 = a.2 <;> simp [h]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ p.2) h
  simp_rw [hinner]
  by_cases h : p.2 = a.2
  · simp [h]
  · simp [h]

theorem sylvesterMat_one_zero {r q : ℕ} :
    sylvesterMat (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin q) (Fin q) ℝ) = 1 := by
  ext p a
  simp only [sylvesterMat, Matrix.of_apply, Matrix.zero_apply, ite_self, sub_zero,
    Matrix.one_apply, Prod.ext_iff]
  by_cases h2 : p.2 = a.2 <;> by_cases h1 : p.1 = a.1 <;> simp [h1, h2]

theorem sylvesterMat_zero_isUnit {r q : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : IsUnit B) :
    IsUnit (sylvesterMat (q := q) B 0) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hmul : sylvesterMat (q := q) B 0 * sylvesterMat (q := q) B⁻¹ 0 = 1 := by
    rw [sylvesterMat_zero_mul, Matrix.mul_nonsing_inv B hdet, sylvesterMat_one_zero]
  have hmul' : sylvesterMat (q := q) B⁻¹ 0 * sylvesterMat (q := q) B 0 = 1 := by
    rw [sylvesterMat_zero_mul, Matrix.nonsing_inv_mul B hdet, sylvesterMat_one_zero]
  exact ⟨⟨sylvesterMat B 0, sylvesterMat B⁻¹ 0, hmul, hmul'⟩, rfl⟩

theorem sylvesterMat_zero_inv {r q : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : IsUnit B) :
    (sylvesterMat (q := q) B 0)⁻¹ = sylvesterMat (q := q) B⁻¹ 0 := by
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hdetS : IsUnit (sylvesterMat (q := q) B 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (sylvesterMat_zero_isUnit hB)
  have hmul : sylvesterMat (q := q) B⁻¹ 0 * sylvesterMat (q := q) B 0 = 1 := by
    rw [sylvesterMat_zero_mul, Matrix.nonsing_inv_mul B hdetB, sylvesterMat_one_zero]
  calc (sylvesterMat (q := q) B 0)⁻¹
      = 1 * (sylvesterMat (q := q) B 0)⁻¹ := (Matrix.one_mul _).symm
    _ = (sylvesterMat (q := q) B⁻¹ 0 * sylvesterMat (q := q) B 0) * (sylvesterMat (q := q) B 0)⁻¹ := by
        rw [hmul]
    _ = sylvesterMat (q := q) B⁻¹ 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetS, Matrix.mul_one]

/-- Smooth explicit Sylvester inverse solving `B U - U D = Y` whenever `sylvesterMat B D`
is invertible (in particular near `d = 0, B ≻ 0`). -/
noncomputable def sylvesterSolve {r q : ℕ}
    (B : Matrix (Fin r) (Fin r) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin q) ℝ :=
  Matrix.of fun i j => ((sylvesterMat B D)⁻¹ *ᵥ (fun p : Fin r × Fin q => Y p.1 p.2)) (i, j)

theorem sylvesterSolve_zero {r q : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : IsUnit B)
    (Y : Matrix (Fin r) (Fin q) ℝ) :
    sylvesterSolve B 0 Y = B⁻¹ * Y := by
  ext i j
  rw [sylvesterSolve, sylvesterMat_zero_inv hB]
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, sylvesterMat, Matrix.zero_apply,
    ite_self, sub_zero, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ j) h

end CayleyAndSylvester

section FastFieldAndPhysicalChart

/-- Chart coordinate projections. -/
def chartZ {r q n : ℕ} (p : ChartSpace r q n) : Matrix (Fin q) (Fin r) ℝ := Matrix.of p.1.1
def chartX {r q n : ℕ} (p : ChartSpace r q n) : Matrix (Fin r) (Fin n) ℝ := Matrix.of p.1.2.1
def chartB {r q n : ℕ} (p : ChartSpace r q n) : Matrix (Fin r) (Fin r) ℝ := symOf p.1.2.2.1
def chartP {r q n : ℕ} (p : ChartSpace r q n) : Matrix (Fin q) (Fin q) ℝ :=
  symOf (fillTraceOne p.1.2.2.2.1)
def chartD {r q n : ℕ} (p : ChartSpace r q n) : ℝ := p.1.2.2.2.2
def chartF {r q n : ℕ} (p : ChartSpace r q n) : Matrix (Fin q) (Fin n) ℝ := Matrix.of p.2

/-- Inter-cluster frame velocity `U(p)` solving `B U - U (d P) = τ⁻¹ B⁻¹ X A fᵀ`. -/
noncomputable def chartU {r q n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : ChartSpace r q n) : Matrix (Fin r) (Fin q) ℝ :=
  let B := chartB p
  let X := chartX p
  let P := chartP p
  let d := chartD p
  let f := chartF p
  sylvesterSolve B (d • P) (τ⁻¹ • (B⁻¹ * X * A * fᵀ))

/-- The explicit fast-time vector field in the physical Cayley boundary chart,
matching the six equations `(z_s, X_s, B_s, P_s, d_s, f_s)` of
`HebbianBoundaryPhysicalChart.md`. -/
noncomputable def fastField {r q n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : ChartSpace r q n) : ChartSpace r q n :=
  let z := chartZ p
  let X := chartX p
  let B := chartB p
  let P := chartP p
  let d := chartD p
  let f := chartF p
  let U := chartU τ A p
  let G := cayleyG z U
  let Kr := cayleyKr z U
  let Kq := cayleyKq z U
  let J := f * A * fᵀ
  let zs := d • G
  let Xs := d • ((2 : ℝ) • (B⁻¹ * X * A) - (2 : ℝ) • X + U * ((d • P) * f) - Kr * X)
  let Bs := d • (τ⁻¹ • (B⁻¹ * X * A * Xᵀ * B⁻¹ - B) + (B * Kr - Kr * B))
  let Ps := τ⁻¹ • (J - J.trace • P) + d • (P * Kq - Kq * P)
  let ds := d * (J.trace - d) * τ⁻¹
  let fs := P⁻¹ * ((2 : ℝ) • (f * A) - Uᵀ * X - τ⁻¹ • (J * f)) +
    (τ⁻¹ - (2 : ℝ)) • (d • f) - d • (Kq * f)
  ((Matrix.of.symm zs, Matrix.of.symm Xs, HebbianPhysicalPullback.upper Bs,
    upperTraceFree Ps, ds), Matrix.of.symm fs)

/-- Boundary equilibrium point `((0, X_*, B_*, P_*, 0), 0)` in chart coordinates. -/
def eqPoint {r q n : ℕ} (XStar : Matrix (Fin r) (Fin n) ℝ)
    (BStar : Matrix (Fin r) (Fin r) ℝ) (PStar : Matrix (Fin q) (Fin q) ℝ) : ChartSpace r q n :=
  ((0, Matrix.of.symm XStar, HebbianPhysicalPullback.upper BStar, upperTraceFree PStar, 0), 0)

/-- The expected boundary linearization `(db, df) ↦ (0, fastBlock τ A proj PStar df)`. -/
noncomputable def bdryLinearization {r q n : ℕ} (τ : ℝ)
    (A proj : Matrix (Fin n) (Fin n) ℝ) (PStar : Matrix (Fin q) (Fin q) ℝ) :
    ChartSpace r q n →L[ℝ] ChartSpace r q n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (0, Matrix.of.symm (fastBlock τ A proj PStar (Matrix.of v.2)))
      map_add' := fun x y => by
        apply Prod.ext
        · simp
        · change Matrix.of.symm (fastBlock τ A proj PStar (Matrix.of x.2 + Matrix.of y.2)) = _
          rw [map_add]
          rfl
      map_smul' := fun c x => by
        apply Prod.ext
        · simp
        · change Matrix.of.symm (fastBlock τ A proj PStar (c • Matrix.of x.2)) = _
          rw [map_smul]
          rfl }

/-- Physical Cayley frame `Q(z) = Q0 * cayleyBlock(z)` indexed on `Fin (r + q)`. -/
noncomputable def chartFrame {r q : ℕ} (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ)
    (z : Matrix (Fin q) (Fin r) ℝ) : Matrix (Fin (r + q)) (Fin (r + q)) ℝ :=
  Q0 * (cayleyBlock z).reindex finSumFinEquiv finSumFinEquiv

/-- Reconstructed physical feedback matrix `M(p) = Q(z) diag(B, d P) Q(z)ᵀ`. -/
noncomputable def chartPhysM {r q n : ℕ} (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ)
    (p : ChartSpace r q n) : Matrix (Fin (r + q)) (Fin (r + q)) ℝ :=
  let Q := chartFrame Q0 (chartZ p)
  let blk := Matrix.fromBlocks (chartB p) 0 0 (chartD p • chartP p)
  Q * blk.reindex finSumFinEquiv finSumFinEquiv * Qᵀ

/-- Reconstructed physical weight matrix `W(p) = Q(z) (X; d P f)`. -/
noncomputable def chartPhysW {r q n : ℕ} (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ)
    (p : ChartSpace r q n) : Matrix (Fin (r + q)) (Fin n) ℝ :=
  let Q := chartFrame Q0 (chartZ p)
  let blk := Matrix.fromRows (chartX p) ((chartD p • chartP p) * chartF p)
  Q * blk.reindex finSumFinEquiv (Equiv.refl (Fin n))

/-- Physical reconstruction chart map `ChartSpace r q n → State (r + q) n`. -/
noncomputable def chartToPhys {r q n : ℕ} (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ)
    (p : ChartSpace r q n) : HebbianPhysicalPullback.State (r + q) n :=
  (Matrix.of.symm (chartPhysW Q0 p), HebbianPhysicalPullback.upper (chartPhysM Q0 p))

theorem chartPhysM_isHermitian {r q n : ℕ} (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ)
    (p : ChartSpace r q n) : (chartPhysM Q0 p).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  change (chartPhysM Q0 p)ᵀ = chartPhysM Q0 p
  have hsymB : (chartB p)ᵀ = chartB p := by
    ext i j
    by_cases h : i ≤ j
    · by_cases h' : j ≤ i
      · have heq : i = j := le_antisymm h h'
        subst heq; rfl
      · simp [chartB, symOf, h, h']
    · have h' : j ≤ i := (le_total i j).resolve_left h
      simp [chartB, symOf, h, h']
  have hsymP : (chartP p)ᵀ = chartP p := by
    ext i j
    by_cases h : i ≤ j
    · by_cases h' : j ≤ i
      · have heq : i = j := le_antisymm h h'
        subst heq; rfl
      · simp [chartP, symOf, h, h']
    · have h' : j ≤ i := (le_total i j).resolve_left h
      simp [chartP, symOf, h, h']
  have hblk : (Matrix.fromBlocks (chartB p) 0 0 (chartD p • chartP p))ᵀ =
      Matrix.fromBlocks (chartB p) 0 0 (chartD p • chartP p) := by
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_smul,
      hsymB, hsymP]
  have hreidx : ((Matrix.fromBlocks (chartB p) 0 0 (chartD p • chartP p)).reindex
      finSumFinEquiv finSumFinEquiv)ᵀ =
      (Matrix.fromBlocks (chartB p) 0 0 (chartD p • chartP p)).reindex
      finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hblk (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  dsimp only [chartPhysM]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hreidx, Matrix.mul_assoc]

section SmoothMatrixCalculus

open scoped Matrix.Norms.Elementwise

private theorem contDiffAt_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {F : E → Matrix α β ℝ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ 1 (fun y => F y i j) x) : ContDiffAt ℝ 1 F x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j

private theorem contDiffAt_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {F : E → Matrix α β ℝ} {x : E}
    (h : ContDiffAt ℝ 1 F x) (i : α) (j : β) : ContDiffAt ℝ 1 (fun y => F y i j) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp h i) j

private theorem contDiffAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F : E → Matrix α β ℝ} {G : E → Matrix β γ ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x) (hG : ContDiffAt ℝ 1 G x) :
    ContDiffAt ℝ 1 (fun y => F y * G y) x := by
  apply contDiffAt_matrix_of_entries
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ =>
    (contDiffAt_matrix_entry hF i l).mul (contDiffAt_matrix_entry hG l j)

private theorem contDiffAt_matrix_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {F : E → Matrix α β ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x) : ContDiffAt ℝ 1 (fun y => (F y)ᵀ) x :=
  contDiffAt_matrix_of_entries fun i j => contDiffAt_matrix_entry hF j i

private theorem contDiffAt_matrix_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [Fintype α] {F : E → Matrix α α ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x) : ContDiffAt ℝ 1 (fun y => (F y).trace) x := by
  change ContDiffAt ℝ 1 (fun y => ∑ i : α, F y i i) x
  exact ContDiffAt.sum fun i _ => contDiffAt_matrix_entry hF i i

private theorem contDiffAt_matrix_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β]
    {M : E → Matrix α β ℝ} {v : E → β → ℝ} {x : E}
    (hM : ContDiffAt ℝ 1 M x) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y => M y *ᵥ v y) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ =>
    (contDiffAt_matrix_entry hM i j).mul (contDiffAt_pi.mp hv j)

private theorem contDiffAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [Fintype α] [DecidableEq α] {D : E → Matrix α α ℝ} {x : E}
    (hD : ContDiffAt ℝ 1 D x) : ContDiffAt ℝ 1 (fun y => (D y).det) x := by
  have hd : ∀ i j, ContDiffAt ℝ 1 (fun y => D y i j) x :=
    fun i j => contDiffAt_matrix_entry hD i j
  simp only [Matrix.det_apply']
  fun_prop

private theorem contDiffAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [Fintype α] [DecidableEq α] {D : E → Matrix α α ℝ} {x : E}
    (hD : ContDiffAt ℝ 1 D x) (hu : IsUnit (D x)) :
    ContDiffAt ℝ 1 (fun y => (D y)⁻¹) x := by
  have hdet : ContDiffAt ℝ 1 (fun y => (D y).det) x := contDiffAt_matrix_det hD
  have hdetne : (D x).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  apply contDiffAt_matrix_of_entries
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (hdet.inv hdetne).mul (contDiffAt_matrix_det ?_)
  apply contDiffAt_matrix_of_entries
  intro u v
  by_cases huv : u = j
  · simp only [Matrix.updateRow_apply, huv, reduceIte]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_apply, huv, reduceIte]
    exact contDiffAt_matrix_entry hD u v

private theorem contDiffAt_chartZ {r q n : ℕ} (p : ChartSpace r q n) :
    ContDiffAt ℝ 1 (chartZ (r := r) (q := q) (n := n)) p :=
  contDiffAt_matrix_of_entries fun i j => by
    change ContDiffAt ℝ 1 (fun y : ChartSpace r q n => y.1.1 i j) p
    fun_prop

private theorem contDiffAt_chartX {r q n : ℕ} (p : ChartSpace r q n) :
    ContDiffAt ℝ 1 (chartX (r := r) (q := q) (n := n)) p :=
  contDiffAt_matrix_of_entries fun i j => by
    change ContDiffAt ℝ 1 (fun y : ChartSpace r q n => y.1.2.1 i j) p
    fun_prop

private theorem contDiffAt_chartB {r q n : ℕ} (p : ChartSpace r q n) :
    ContDiffAt ℝ 1 (chartB (r := r) (q := q) (n := n)) p :=
  contDiffAt_matrix_of_entries fun i j => by
    by_cases h : i ≤ j <;> simp only [chartB, symOf, Matrix.of_apply, h, reduceDIte] <;> fun_prop

private theorem contDiffAt_chartP {r q n : ℕ} (p : ChartSpace r q n) :
    ContDiffAt ℝ 1 (chartP (r := r) (q := q) (n := n)) p :=
  contDiffAt_matrix_of_entries fun i j => by
    by_cases h : i ≤ j
    · simp only [chartP, symOf, Matrix.of_apply, h, reduceDIte, fillTraceOne]
      by_cases h0 : i.1 = 0 ∧ j.1 = 0
      · simp only [dif_pos h0]
        refine contDiffAt_const.sub (ContDiffAt.sum fun l _ => ?_)
        by_cases hl : l.1 = 0
        · simp only [dif_pos hl]; exact contDiffAt_const
        · simp only [dif_neg hl]; fun_prop
      · simp only [dif_neg h0]; fun_prop
    · simp only [chartP, symOf, Matrix.of_apply, h, reduceDIte, fillTraceOne]
      by_cases h0 : j.1 = 0 ∧ i.1 = 0
      · simp only [dif_pos h0]
        refine contDiffAt_const.sub (ContDiffAt.sum fun l _ => ?_)
        by_cases hl : l.1 = 0
        · simp only [dif_pos hl]; exact contDiffAt_const
        · simp only [dif_neg hl]; fun_prop
      · simp only [dif_neg h0]; fun_prop

private theorem contDiffAt_chartD {r q n : ℕ} (p : ChartSpace r q n) :
    ContDiffAt ℝ 1 (chartD (r := r) (q := q) (n := n)) p := by
  change ContDiffAt ℝ 1 (fun y : ChartSpace r q n => y.1.2.2.2.2) p
  fun_prop

private theorem contDiffAt_chartF {r q n : ℕ} (p : ChartSpace r q n) :
    ContDiffAt ℝ 1 (chartF (r := r) (q := q) (n := n)) p :=
  contDiffAt_matrix_of_entries fun i j => by
    change ContDiffAt ℝ 1 (fun y : ChartSpace r q n => y.2 i j) p
    fun_prop

private theorem contDiffAt_sylvesterMat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℕ} {B : E → Matrix (Fin r) (Fin r) ℝ} {D : E → Matrix (Fin q) (Fin q) ℝ} {x : E}
    (hB : ContDiffAt ℝ 1 B x) (hD : ContDiffAt ℝ 1 D x) :
    ContDiffAt ℝ 1 (fun y => sylvesterMat (B y) (D y)) x := by
  apply contDiffAt_matrix_of_entries
  intro p a
  simp only [sylvesterMat, Matrix.of_apply]
  refine ContDiffAt.sub ?_ ?_
  · by_cases h : p.2 = a.2
    · simp only [h, reduceIte]; exact contDiffAt_matrix_entry hB p.1 a.1
    · simp only [h, reduceIte]; exact contDiffAt_const
  · by_cases h : p.1 = a.1
    · simp only [h, reduceIte]; exact contDiffAt_matrix_entry hD a.2 p.2
    · simp only [h, reduceIte]; exact contDiffAt_const

private theorem contDiffAt_sylvesterSolve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℕ} {B : E → Matrix (Fin r) (Fin r) ℝ} {D : E → Matrix (Fin q) (Fin q) ℝ}
    {Y : E → Matrix (Fin r) (Fin q) ℝ} {x : E}
    (hB : ContDiffAt ℝ 1 B x) (hD : ContDiffAt ℝ 1 D x) (hY : ContDiffAt ℝ 1 Y x)
    (hu : IsUnit (sylvesterMat (B x) (D x))) :
    ContDiffAt ℝ 1 (fun y => sylvesterSolve (B y) (D y) (Y y)) x := by
  have hSinv := contDiffAt_matrix_inv (contDiffAt_sylvesterMat hB hD) hu
  have hYv : ContDiffAt ℝ 1 (fun y (p : Fin r × Fin q) => Y y p.1 p.2) x :=
    contDiffAt_pi.mpr fun p => contDiffAt_matrix_entry hY p.1 p.2
  have hmv := contDiffAt_matrix_mulVec hSinv hYv
  exact contDiffAt_matrix_of_entries fun i j => contDiffAt_pi.mp hmv (i, j)

private theorem contDiffAt_cayleyDiffMat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℕ} {Z : E → Matrix (Fin q) (Fin r) ℝ} {x : E}
    (hZ : ContDiffAt ℝ 1 Z x) :
    ContDiffAt ℝ 1 (fun y => cayleyDiffMat (Z y)) x := by
  apply contDiffAt_matrix_of_entries
  intro p a
  simp only [cayleyDiffMat, Matrix.of_apply]
  exact contDiffAt_const.add
    ((contDiffAt_matrix_entry hZ p.1 a.2).mul (contDiffAt_matrix_entry hZ a.1 p.2))

private theorem contDiffAt_cayleyG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℕ} {Z : E → Matrix (Fin q) (Fin r) ℝ} {U : E → Matrix (Fin r) (Fin q) ℝ} {x : E}
    (hZ : ContDiffAt ℝ 1 Z x) (hU : ContDiffAt ℝ 1 U x) (hu : IsUnit (cayleyDiffMat (Z x))) :
    ContDiffAt ℝ 1 (fun y => cayleyG (Z y) (U y)) x := by
  have hMinv := contDiffAt_matrix_inv (contDiffAt_cayleyDiffMat hZ) hu
  have hL : ContDiffAt ℝ 1 (fun y => (1 : Matrix (Fin q) (Fin q) ℝ) + Z y * (Z y)ᵀ) x :=
    contDiffAt_const.add (contDiffAt_matrix_mul hZ (contDiffAt_matrix_transpose hZ))
  have hR : ContDiffAt ℝ 1 (fun y => (1 : Matrix (Fin r) (Fin r) ℝ) + (Z y)ᵀ * Z y) x :=
    contDiffAt_const.add (contDiffAt_matrix_mul (contDiffAt_matrix_transpose hZ) hZ)
  have hrhs : ContDiffAt ℝ 1
      (fun y => ((1 : ℝ) / 2) • (((1 : Matrix (Fin q) (Fin q) ℝ) + Z y * (Z y)ᵀ) *
        (U y)ᵀ * ((1 : Matrix (Fin r) (Fin r) ℝ) + (Z y)ᵀ * Z y))) x :=
    (contDiffAt_matrix_mul (contDiffAt_matrix_mul hL (contDiffAt_matrix_transpose hU)) hR).const_smul
      ((1 : ℝ) / 2)
  have hrv : ContDiffAt ℝ 1 (fun y (p : Fin q × Fin r) =>
      (((1 : ℝ) / 2) • (((1 : Matrix (Fin q) (Fin q) ℝ) + Z y * (Z y)ᵀ) *
        (U y)ᵀ * ((1 : Matrix (Fin r) (Fin r) ℝ) + (Z y)ᵀ * Z y))) p.1 p.2) x :=
    contDiffAt_pi.mpr fun p => contDiffAt_matrix_entry hrhs p.1 p.2
  have hmv := contDiffAt_matrix_mulVec hMinv hrv
  exact contDiffAt_matrix_of_entries fun i j => contDiffAt_pi.mp hmv (i, j)

private theorem contDiffAt_cayleyKr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℕ} {Z : E → Matrix (Fin q) (Fin r) ℝ} {U : E → Matrix (Fin r) (Fin q) ℝ} {x : E}
    (hZ : ContDiffAt ℝ 1 Z x) (hU : ContDiffAt ℝ 1 U x)
    (huDiff : IsUnit (cayleyDiffMat (Z x)))
    (huR : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + (Z x)ᵀ * Z x)) :
    ContDiffAt ℝ 1 (fun y => cayleyKr (Z y) (U y)) x := by
  have hG := contDiffAt_cayleyG hZ hU huDiff
  have hAr := contDiffAt_matrix_inv
    (contDiffAt_const.add (contDiffAt_matrix_mul (contDiffAt_matrix_transpose hZ) hZ)) huR
  have hmid := (contDiffAt_matrix_mul (contDiffAt_matrix_transpose hZ) hG).sub
    (contDiffAt_matrix_mul (contDiffAt_matrix_transpose hG) hZ)
  exact (contDiffAt_matrix_mul (contDiffAt_matrix_mul hAr hmid) hAr).const_smul (2 : ℝ)

private theorem contDiffAt_cayleyKq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℕ} {Z : E → Matrix (Fin q) (Fin r) ℝ} {U : E → Matrix (Fin r) (Fin q) ℝ} {x : E}
    (hZ : ContDiffAt ℝ 1 Z x) (hU : ContDiffAt ℝ 1 U x)
    (huDiff : IsUnit (cayleyDiffMat (Z x)))
    (huQ : IsUnit ((1 : Matrix (Fin q) (Fin q) ℝ) + Z x * (Z x)ᵀ)) :
    ContDiffAt ℝ 1 (fun y => cayleyKq (Z y) (U y)) x := by
  have hG := contDiffAt_cayleyG hZ hU huDiff
  have hAq := contDiffAt_matrix_inv
    (contDiffAt_const.add (contDiffAt_matrix_mul hZ (contDiffAt_matrix_transpose hZ))) huQ
  have hmid := (contDiffAt_matrix_mul hZ (contDiffAt_matrix_transpose hG)).sub
    (contDiffAt_matrix_mul hG (contDiffAt_matrix_transpose hZ))
  exact (contDiffAt_matrix_mul (contDiffAt_matrix_mul hAq hmid) hAq).const_smul (2 : ℝ)

private theorem symOf_upper_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    symOf (HebbianPhysicalPullback.upper M) = M := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf, HebbianPhysicalPullback.upper, hij]
  · simpa [symOf, HebbianPhysicalPullback.upper, hij] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hM).eq i) j

private theorem chartB_eqPoint {r q n : ℕ} {XStar : Matrix (Fin r) (Fin n) ℝ}
    {BStar : Matrix (Fin r) (Fin r) ℝ} {PStar : Matrix (Fin q) (Fin q) ℝ}
    (hB : BStar.IsHermitian) :
    chartB (eqPoint XStar BStar PStar) = BStar :=
  symOf_upper_eq hB

private theorem chartP_eqPoint {r q n : ℕ} (hq : 0 < q) {XStar : Matrix (Fin r) (Fin n) ℝ}
    {BStar : Matrix (Fin r) (Fin r) ℝ} {PStar : Matrix (Fin q) (Fin q) ℝ}
    (hP : PStar.IsHermitian) (hPtr : PStar.trace = 1) :
    chartP (eqPoint XStar BStar PStar) = PStar :=
  symOf_fillTraceOne_upperTraceFree hq hP hPtr

private theorem chartU_contDiffAt {r q n : ℕ} (hq : 0 < q) (τ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {XStar : Matrix (Fin r) (Fin n) ℝ} {BStar : Matrix (Fin r) (Fin r) ℝ}
    {PStar : Matrix (Fin q) (Fin q) ℝ}
    (hB : BStar.PosDef) (hP : PStar.PosDef) (hPtr : PStar.trace = 1) :
    ContDiffAt ℝ 1 (chartU τ A) (eqPoint XStar BStar PStar) := by
  let p0 := eqPoint XStar BStar PStar
  have hB0 : chartB p0 = BStar := chartB_eqPoint hB.isHermitian
  have hP0 : chartP p0 = PStar := chartP_eqPoint hq hP.isHermitian hPtr
  have hd0 : chartD p0 = 0 := rfl
  have huB : IsUnit (chartB p0) := by rw [hB0]; exact hB.isUnit
  have huS : IsUnit (sylvesterMat (chartB p0) (chartD p0 • chartP p0)) := by
    rw [hd0, zero_smul, hB0]
    exact sylvesterMat_zero_isUnit hB.isUnit
  have hBinv := contDiffAt_matrix_inv (contDiffAt_chartB p0) huB
  have hY : ContDiffAt ℝ 1
      (fun y : ChartSpace r q n => τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartF y)ᵀ)) p0 :=
    (contDiffAt_matrix_mul
      (contDiffAt_matrix_mul (contDiffAt_matrix_mul hBinv (contDiffAt_chartX p0))
        (contDiffAt_const (c := A)))
      (contDiffAt_matrix_transpose (contDiffAt_chartF p0))).const_smul τ⁻¹
  exact contDiffAt_sylvesterSolve (contDiffAt_chartB p0)
    ((contDiffAt_chartD p0).smul (contDiffAt_chartP p0)) hY huS

/-- `fastField` is `C¹` in a neighborhood of any mixed-rank boundary equilibrium
with `B_* ≻ 0` and `P_* ≻ 0`, `tr P_* = 1`. -/
theorem fastField_contDiffAt {r q n : ℕ} (hq : 0 < q) (τ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {XStar : Matrix (Fin r) (Fin n) ℝ} {BStar : Matrix (Fin r) (Fin r) ℝ}
    {PStar : Matrix (Fin q) (Fin q) ℝ}
    (hB : BStar.PosDef) (hP : PStar.PosDef) (hPtr : PStar.trace = 1) :
    ContDiffAt ℝ 1 (fastField τ A) (eqPoint XStar BStar PStar) := by
  let p0 := eqPoint XStar BStar PStar
  have hZ0 : chartZ p0 = 0 := rfl
  have hB0 : chartB p0 = BStar := chartB_eqPoint hB.isHermitian
  have hP0 : chartP p0 = PStar := chartP_eqPoint hq hP.isHermitian hPtr
  have hZ := contDiffAt_chartZ p0
  have hX := contDiffAt_chartX p0
  have hBcd := contDiffAt_chartB p0
  have hPcd := contDiffAt_chartP p0
  have hD := contDiffAt_chartD p0
  have hF := contDiffAt_chartF p0
  have hU := chartU_contDiffAt hq τ A (XStar := XStar) hB hP hPtr
  have huDiff : IsUnit (cayleyDiffMat (chartZ p0)) := by
    rw [hZ0, cayleyDiffMat_zero]; exact isUnit_one
  have huR : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + (chartZ p0)ᵀ * chartZ p0) := by
    rw [hZ0, Matrix.transpose_zero, Matrix.zero_mul, add_zero]; exact isUnit_one
  have huQ : IsUnit ((1 : Matrix (Fin q) (Fin q) ℝ) + chartZ p0 * (chartZ p0)ᵀ) := by
    rw [hZ0, Matrix.transpose_zero, Matrix.zero_mul, add_zero]; exact isUnit_one
  have huB : IsUnit (chartB p0) := by rw [hB0]; exact hB.isUnit
  have huP : IsUnit (chartP p0) := by rw [hP0]; exact hP.isUnit
  have hBinv := contDiffAt_matrix_inv hBcd huB
  have hPinv := contDiffAt_matrix_inv hPcd huP
  have hG := contDiffAt_cayleyG hZ hU huDiff
  have hKr := contDiffAt_cayleyKr hZ hU huDiff huR
  have hKq := contDiffAt_cayleyKq hZ hU huDiff huQ
  have hJ : ContDiffAt ℝ 1 (fun y : ChartSpace r q n => chartF y * A * (chartF y)ᵀ) p0 :=
    contDiffAt_matrix_mul (contDiffAt_matrix_mul hF (contDiffAt_const (c := A)))
      (contDiffAt_matrix_transpose hF)
  have hJtr := contDiffAt_matrix_trace hJ
  have hzs : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      Matrix.of.symm (chartD y • cayleyG (chartZ y) (chartU τ A y))) p0 :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_matrix_entry (hD.smul hG) i j
  have hXs_mat : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      chartD y • ((2 : ℝ) • ((chartB y)⁻¹ * chartX y * A) - (2 : ℝ) • chartX y +
        chartU τ A y * ((chartD y • chartP y) * chartF y) -
        cayleyKr (chartZ y) (chartU τ A y) * chartX y)) p0 := by
    have h1 := (contDiffAt_matrix_mul (contDiffAt_matrix_mul hBinv hX)
      (contDiffAt_const (c := A))).const_smul (2 : ℝ)
    have h2 := hX.const_smul (2 : ℝ)
    have h3 := contDiffAt_matrix_mul hU (contDiffAt_matrix_mul (hD.smul hPcd) hF)
    have h4 := contDiffAt_matrix_mul hKr hX
    exact hD.smul (((h1.sub h2).add h3).sub h4)
  have hXs : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      Matrix.of.symm (chartD y • ((2 : ℝ) • ((chartB y)⁻¹ * chartX y * A) - (2 : ℝ) • chartX y +
        chartU τ A y * ((chartD y • chartP y) * chartF y) -
        cayleyKr (chartZ y) (chartU τ A y) * chartX y))) p0 :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_matrix_entry hXs_mat i j
  have hBs_mat : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      chartD y • (τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartX y)ᵀ * (chartB y)⁻¹ - chartB y) +
        (chartB y * cayleyKr (chartZ y) (chartU τ A y) -
          cayleyKr (chartZ y) (chartU τ A y) * chartB y))) p0 := by
    have h1 := ((contDiffAt_matrix_mul
        (contDiffAt_matrix_mul
          (contDiffAt_matrix_mul (contDiffAt_matrix_mul hBinv hX) (contDiffAt_const (c := A)))
          (contDiffAt_matrix_transpose hX)) hBinv).sub hBcd).const_smul τ⁻¹
    have h2 := (contDiffAt_matrix_mul hBcd hKr).sub (contDiffAt_matrix_mul hKr hBcd)
    exact hD.smul (h1.add h2)
  have hBs : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      HebbianPhysicalPullback.upper (chartD y •
        (τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartX y)ᵀ * (chartB y)⁻¹ - chartB y) +
        (chartB y * cayleyKr (chartZ y) (chartU τ A y) -
          cayleyKr (chartZ y) (chartU τ A y) * chartB y)))) p0 :=
    contDiffAt_pi.mpr fun ij => contDiffAt_matrix_entry hBs_mat ij.1.1 ij.1.2
  have hPs_mat : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      τ⁻¹ • (chartF y * A * (chartF y)ᵀ - (chartF y * A * (chartF y)ᵀ).trace • chartP y) +
        chartD y • (chartP y * cayleyKq (chartZ y) (chartU τ A y) -
          cayleyKq (chartZ y) (chartU τ A y) * chartP y)) p0 := by
    have h1 := (hJ.sub (hJtr.smul hPcd)).const_smul τ⁻¹
    have h2 := hD.smul ((contDiffAt_matrix_mul hPcd hKq).sub (contDiffAt_matrix_mul hKq hPcd))
    exact h1.add h2
  have hPs : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      upperTraceFree (τ⁻¹ • (chartF y * A * (chartF y)ᵀ -
        (chartF y * A * (chartF y)ᵀ).trace • chartP y) +
        chartD y • (chartP y * cayleyKq (chartZ y) (chartU τ A y) -
          cayleyKq (chartZ y) (chartU τ A y) * chartP y))) p0 :=
    contDiffAt_pi.mpr fun ij => contDiffAt_matrix_entry hPs_mat ij.1.1.1 ij.1.1.2
  have hds : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      chartD y * ((chartF y * A * (chartF y)ᵀ).trace - chartD y) * τ⁻¹) p0 :=
    (hD.mul (hJtr.sub hD)).mul contDiffAt_const
  have hfs_mat : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      (chartP y)⁻¹ * ((2 : ℝ) • (chartF y * A) - (chartU τ A y)ᵀ * chartX y -
        τ⁻¹ • (chartF y * A * (chartF y)ᵀ * chartF y)) +
        (τ⁻¹ - (2 : ℝ)) • (chartD y • chartF y) -
        chartD y • (cayleyKq (chartZ y) (chartU τ A y) * chartF y)) p0 := by
    have h1 := contDiffAt_matrix_mul hPinv
      ((((contDiffAt_matrix_mul hF (contDiffAt_const (c := A))).const_smul (2 : ℝ)).sub
        (contDiffAt_matrix_mul (contDiffAt_matrix_transpose hU) hX)).sub
        ((contDiffAt_matrix_mul hJ hF).const_smul τ⁻¹))
    have h2 := (hD.smul hF).const_smul (τ⁻¹ - (2 : ℝ))
    have h3 := hD.smul (contDiffAt_matrix_mul hKq hF)
    exact (h1.add h2).sub h3
  have hfs : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      Matrix.of.symm ((chartP y)⁻¹ * ((2 : ℝ) • (chartF y * A) - (chartU τ A y)ᵀ * chartX y -
        τ⁻¹ • (chartF y * A * (chartF y)ᵀ * chartF y)) +
        (τ⁻¹ - (2 : ℝ)) • (chartD y • chartF y) -
        chartD y • (cayleyKq (chartZ y) (chartU τ A y) * chartF y))) p0 :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_matrix_entry hfs_mat i j
  exact (hzs.prodMk (hXs.prodMk (hBs.prodMk (hPs.prodMk hds)))).prodMk hfs

-- Derivative helpers for products vanishing at `x`.

private noncomputable def mulLeftCLM {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) : Matrix β γ ℝ →L[ℝ] Matrix α γ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => M * X
      map_add' := fun X Y => Matrix.mul_add M X Y
      map_smul' := fun c X => Matrix.mul_smul M c X }

private noncomputable def mulRightCLM {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix β γ ℝ) : Matrix α β ℝ →L[ℝ] Matrix α γ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X * M
      map_add' := fun X Y => Matrix.add_mul X Y M
      map_smul' := fun c X => Matrix.smul_mul c X M }

private noncomputable def transposeCLM {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℝ →L[ℝ] Matrix β α ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }

private noncomputable def mulVecCLM {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : (β → ℝ) →L[ℝ] (α → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => M *ᵥ v
      map_add' := Matrix.mulVec_add M
      map_smul' := Matrix.mulVec_smul M }

private theorem hasFDerivAt_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {F : E → Matrix α β ℝ}
    {dF : E →L[ℝ] Matrix α β ℝ} {x : E} (h : HasFDerivAt F dF x) (i : α) (j : β) :
    HasFDerivAt (fun y => F y i j)
      (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp dF) x := by
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => β → ℝ) i).hasFDerivAt).comp x h
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) j).hasFDerivAt).comp x h1
  exact h2.congr_fderiv (by ext v; rfl)

private theorem hasFDerivAt_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {F : E → Matrix α β ℝ}
    {dF : E →L[ℝ] Matrix α β ℝ} {x : E}
    (h : ∀ i j, HasFDerivAt (fun y => F y i j)
      (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp dF) x) :
    HasFDerivAt F dF x := by
  have hpi : HasFDerivAt (fun y (i : α) (j : β) => F y i j)
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp dF) x :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => h i j
  exact hpi.congr_fderiv (by ext v i j; rfl)

private theorem hasFDerivAt_matrix_mul_zero_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F : E → Matrix α β ℝ} {G : E → Matrix β γ ℝ} {dG : E →L[ℝ] Matrix β γ ℝ} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : HasFDerivAt G dG x) (hG0 : G x = 0) :
    HasFDerivAt (fun y => F y * G y) ((mulLeftCLM (F x)).comp dG) x := by
  apply hasFDerivAt_matrix_of_entries
  intro i j
  have hsum : HasFDerivAt (fun y => ∑ l : β, F y i l * G y l j)
      (∑ l : β, (F x i l • (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj l)).comp dG) +
        G x l j • (((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.proj i)).comp (fderiv ℝ F x)))) x :=
    HasFDerivAt.fun_sum fun l _ =>
      (hasFDerivAt_matrix_entry hF.hasFDerivAt i l).mul (hasFDerivAt_matrix_entry hG l j)
  apply hsum.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [mulLeftCLM, hG0]
  change ∑ l : β, F x i l * dG v l j = (F x * dG v) i j
  rw [Matrix.mul_apply]

private theorem hasFDerivAt_matrix_mul_zero_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F : E → Matrix α β ℝ} {dF : E →L[ℝ] Matrix α β ℝ} {G : E → Matrix β γ ℝ} {x : E}
    (hF : HasFDerivAt F dF x) (hG : DifferentiableAt ℝ G x) (hF0 : F x = 0) :
    HasFDerivAt (fun y => F y * G y) ((mulRightCLM (G x)).comp dF) x := by
  apply hasFDerivAt_matrix_of_entries
  intro i j
  have hsum : HasFDerivAt (fun y => ∑ l : β, F y i l * G y l j)
      (∑ l : β, (F x i l • (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj l)).comp (fderiv ℝ G x)) +
        G x l j • (((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.proj i)).comp dF))) x :=
    HasFDerivAt.fun_sum fun l _ =>
      (hasFDerivAt_matrix_entry hF i l).mul (hasFDerivAt_matrix_entry hG.hasFDerivAt l j)
  apply hsum.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [mulRightCLM, hF0]
  change ∑ l : β, G x l j * dF v i l = (dF v * G x) i j
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem hasFDerivAt_matrix_mul_zero_both {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F : E → Matrix α β ℝ} {G : E → Matrix β γ ℝ} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (hF0 : F x = 0) (hG0 : G x = 0) :
    HasFDerivAt (fun y => F y * G y) (0 : E →L[ℝ] Matrix α γ ℝ) x := by
  have h := hasFDerivAt_matrix_mul_zero_right hF hG.hasFDerivAt hG0
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  ext i j
  simp [mulLeftCLM, hF0]

private theorem hasFDerivAt_matrix_mulVec_zero_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α β : Type*} [Fintype α] [Fintype β]
    {M : E → Matrix α β ℝ} {v : E → β → ℝ} {dv : E →L[ℝ] (β → ℝ)} {x : E}
    (hM : DifferentiableAt ℝ M x) (hv : HasFDerivAt v dv x) (hv0 : v x = 0) :
    HasFDerivAt (fun y => M y *ᵥ v y) ((mulVecCLM (M x)).comp dv) x := by
  have hpi : HasFDerivAt (fun y i => (M y *ᵥ v y) i)
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i).comp ((mulVecCLM (M x)).comp dv)) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    have hvj : ∀ j : β, HasFDerivAt (fun y => v y j) ((ContinuousLinearMap.proj j).comp dv) x :=
      fun j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) j).hasFDerivAt).comp x hv
    have hsum : HasFDerivAt (fun y => ∑ j : β, M y i j * v y j)
        (∑ j : β, (M x i j • ((ContinuousLinearMap.proj j).comp dv) +
          v x j • (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp (fderiv ℝ M x)))) x :=
      HasFDerivAt.fun_sum fun j _ =>
        (hasFDerivAt_matrix_entry hM.hasFDerivAt i j).mul (hvj j)
    apply hsum.congr_fderiv
    apply ContinuousLinearMap.ext
    intro h
    simp [mulVecCLM, hv0, Matrix.mulVec, dotProduct]
  exact hpi.congr_fderiv (ContinuousLinearMap.ext fun h => funext fun i => rfl)

private theorem hasFDerivAt_smul_zero_both {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E → ℝ} {g : E → F} {x : E}
    (ha : DifferentiableAt ℝ a x) (hg : DifferentiableAt ℝ g x) (ha0 : a x = 0) (hg0 : g x = 0) :
    HasFDerivAt (fun y => a y • g y) (0 : E →L[ℝ] F) x := by
  apply (ha.hasFDerivAt.smul hg.hasFDerivAt).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [ha0, hg0]

private theorem hasFDerivAt_matrix_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : Type*} [Fintype α] [Fintype β] {F : E → Matrix α β ℝ} {dF : E →L[ℝ] Matrix α β ℝ}
    {x : E} (hF : HasFDerivAt F dF x) :
    HasFDerivAt (fun y => (F y)ᵀ) (transposeCLM.comp dF) x :=
  (transposeCLM (α := α) (β := β)).hasFDerivAt.comp x hF

private theorem hasFDerivAt_chartF {r q n : ℕ} (p : ChartSpace r q n) :
    HasFDerivAt (chartF (r := r) (q := q) (n := n))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : ChartSpace r q n => Matrix.of v.2
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          ChartSpace r q n →ₗ[ℝ] Matrix (Fin q) (Fin n) ℝ)) p := by
  apply hasFDerivAt_matrix_of_entries
  intro i j
  have h0 := (ContinuousLinearMap.snd ℝ (ChartBase r q n) (Fin q → Fin n → ℝ)).hasFDerivAt (x := p)
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => Fin n → ℝ) i).hasFDerivAt).comp p h0
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt).comp p h1
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- Exact strict Fréchet derivative of `fastField` at a mixed-rank boundary equilibrium:
all base derivatives vanish, and the fast-coordinate derivative is
`HebbianBoundaryUnstable.fastBlock τ A (F_*ᵀ * F_*) P_*`. -/
theorem fastField_hasStrictFDerivAt {r q n : ℕ} (hq : 0 < q) (τ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {XStar : Matrix (Fin r) (Fin n) ℝ} {BStar : Matrix (Fin r) (Fin r) ℝ}
    {PStar : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : BStar.PosDef) (hP : PStar.PosDef) (hPtr : PStar.trace = 1)
    (hFF : (BStar⁻¹ * XStar) * (BStar⁻¹ * XStar)ᵀ = 1)
    (hFA : (BStar⁻¹ * XStar) * A = BStar * (BStar⁻¹ * XStar)) :
    HasStrictFDerivAt (fastField τ A)
      (bdryLinearization τ A ((BStar⁻¹ * XStar)ᵀ * (BStar⁻¹ * XStar)) PStar)
      (eqPoint XStar BStar PStar) := by
  let p0 := eqPoint XStar BStar PStar
  let FStar := BStar⁻¹ * XStar
  let proj := FStarᵀ * FStar
  have hcont : ContDiffAt ℝ 1 (fastField τ A) p0 := fastField_contDiffAt hq τ A hB hP hPtr
  have hstrict := hcont.hasStrictFDerivAt (by norm_num)
  suffices hfd : HasFDerivAt (fastField τ A) (bdryLinearization τ A proj PStar) p0 by
    rwa [hfd.fderiv] at hstrict
  -- Values at p0
  have hZ0 : chartZ p0 = 0 := rfl
  have hX0 : chartX p0 = XStar := rfl
  have hB0 : chartB p0 = BStar := chartB_eqPoint hB.isHermitian
  have hP0 : chartP p0 = PStar := chartP_eqPoint hq hP.isHermitian hPtr
  have hD0 : chartD p0 = 0 := rfl
  have hF0 : chartF p0 = 0 := rfl
  have hU0 : chartU τ A p0 = 0 := by
    change sylvesterSolve (chartB p0) (chartD p0 • chartP p0)
      (τ⁻¹ • ((chartB p0)⁻¹ * chartX p0 * A * (chartF p0)ᵀ)) = 0
    rw [hD0, zero_smul, hB0, hF0, Matrix.transpose_zero, Matrix.mul_zero, smul_zero,
      sylvesterSolve_zero hB.isUnit, Matrix.mul_zero]
  have hG0 : cayleyG (chartZ p0) (chartU τ A p0) = 0 := by
    rw [hZ0, hU0]
    ext i j
    simp [cayleyG, cayleyDiffMat_zero]
  have hKr0 : cayleyKr (chartZ p0) (chartU τ A p0) = 0 := by
    rw [hZ0, hU0]
    simp [cayleyKr, cayleyG, cayleyDiffMat_zero]
  have hKq0 : cayleyKq (chartZ p0) (chartU τ A p0) = 0 := by
    rw [hZ0, hU0]
    simp [cayleyKq, cayleyG, cayleyDiffMat_zero]
  -- Active equilibrium identities at p0
  have hdetB : IsUnit BStar.det := (Matrix.isUnit_iff_isUnit_det BStar).mp hB.isUnit
  have hBinvX : BStar * FStar = XStar := by
    dsimp only [FStar]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv BStar hdetB, Matrix.one_mul]
  have hXeq : (2 : ℝ) • (BStar⁻¹ * XStar * A) - (2 : ℝ) • XStar = 0 := by
    rw [hFA, hBinvX, sub_self]
  have hBsym : BStarᵀ = BStar := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq
  have hBinvSym : (BStar⁻¹)ᵀ = BStar⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hBsym]
  have hFT : FStarᵀ = XStarᵀ * BStar⁻¹ := by
    dsimp only [FStar]
    rw [Matrix.transpose_mul, hBinvSym]
  have hBeq : BStar⁻¹ * XStar * A * XStarᵀ * BStar⁻¹ - BStar = 0 := by
    calc BStar⁻¹ * XStar * A * XStarᵀ * BStar⁻¹ - BStar
        = FStar * A * (XStarᵀ * BStar⁻¹) - BStar := by simp [FStar, Matrix.mul_assoc]
      _ = FStar * A * FStarᵀ - BStar := by rw [← hFT]
      _ = (BStar * FStar) * FStarᵀ - BStar := by rw [hFA]
      _ = BStar * (FStar * FStarᵀ) - BStar := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hFF, Matrix.mul_one, sub_self]
  -- Differentiability facts at p0
  have hZcd := contDiffAt_chartZ p0
  have hXcd := contDiffAt_chartX p0
  have hBcd := contDiffAt_chartB p0
  have hPcd := contDiffAt_chartP p0
  have hDcd := contDiffAt_chartD p0
  have hFcd := contDiffAt_chartF p0
  have hUcd := chartU_contDiffAt hq τ A (XStar := XStar) hB hP hPtr
  have huDiff : IsUnit (cayleyDiffMat (chartZ p0)) := by
    rw [hZ0, cayleyDiffMat_zero]; exact isUnit_one
  have huR : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + (chartZ p0)ᵀ * chartZ p0) := by
    rw [hZ0, Matrix.transpose_zero, Matrix.zero_mul, add_zero]; exact isUnit_one
  have huQ : IsUnit ((1 : Matrix (Fin q) (Fin q) ℝ) + chartZ p0 * (chartZ p0)ᵀ) := by
    rw [hZ0, Matrix.transpose_zero, Matrix.zero_mul, add_zero]; exact isUnit_one
  have huB : IsUnit (chartB p0) := by rw [hB0]; exact hB.isUnit
  have huP : IsUnit (chartP p0) := by rw [hP0]; exact hP.isUnit
  have hBinvcd := contDiffAt_matrix_inv hBcd huB
  have hPinvcd := contDiffAt_matrix_inv hPcd huP
  have hGcd := contDiffAt_cayleyG hZcd hUcd huDiff
  have hKrcd := contDiffAt_cayleyKr hZcd hUcd huDiff huR
  have hKqcd := contDiffAt_cayleyKq hZcd hUcd huDiff huQ
  have hJcd : ContDiffAt ℝ 1 (fun y : ChartSpace r q n => chartF y * A * (chartF y)ᵀ) p0 :=
    contDiffAt_matrix_mul (contDiffAt_matrix_mul hFcd (contDiffAt_const (c := A)))
      (contDiffAt_matrix_transpose hFcd)
  have hJtrcd := contDiffAt_matrix_trace hJcd
  have hXd := hXcd.differentiableAt (by norm_num)
  have hPd := hPcd.differentiableAt (by norm_num)
  have hDd := hDcd.differentiableAt (by norm_num)
  have hFd := hFcd.differentiableAt (by norm_num)
  have hPinvd := hPinvcd.differentiableAt (by norm_num)
  have hGd := hGcd.differentiableAt (by norm_num)
  -- J = f * A * fᵀ vanishes with zero derivative at p0
  have hJ0 : (fun y : ChartSpace r q n => chartF y * A * (chartF y)ᵀ) p0 = 0 := by
    simp [hF0]
  have hJd0 : HasFDerivAt (fun y : ChartSpace r q n => chartF y * A * (chartF y)ᵀ)
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin q) ℝ) p0 := by
    have h1 : DifferentiableAt ℝ (fun y : ChartSpace r q n => chartF y * A) p0 :=
      (contDiffAt_matrix_mul hFcd (contDiffAt_const (c := A))).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (fun y : ChartSpace r q n => (chartF y)ᵀ) p0 :=
      (contDiffAt_matrix_transpose hFcd).differentiableAt (by norm_num)
    exact hasFDerivAt_matrix_mul_zero_both h1 h2 (by simp [hF0]) (by simp [hF0])
  have hJtrd0 : HasFDerivAt (fun y : ChartSpace r q n => (chartF y * A * (chartF y)ᵀ).trace)
      (0 : ChartSpace r q n →L[ℝ] ℝ) p0 := by
    have hsum : HasFDerivAt (fun y : ChartSpace r q n => ∑ i : Fin q, (chartF y * A * (chartF y)ᵀ) i i)
        (∑ i : Fin q, (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.proj i)).comp
          (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin q) ℝ))) p0 :=
      HasFDerivAt.fun_sum fun i _ => hasFDerivAt_matrix_entry hJd0 i i
    apply hsum.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp
  -- 1. Derivative of z_s is 0
  have hdzs_mat : HasFDerivAt (fun y : ChartSpace r q n =>
      chartD y • cayleyG (chartZ y) (chartU τ A y))
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin r) ℝ) p0 :=
    hasFDerivAt_smul_zero_both hDd hGd hD0 hG0
  have hdzs : HasFDerivAt (fun y : ChartSpace r q n =>
      Matrix.of.symm (chartD y • cayleyG (chartZ y) (chartU τ A y)))
      (0 : ChartSpace r q n →L[ℝ] (Fin q → Fin r → ℝ)) p0 := by
    have hpi : HasFDerivAt (fun y (i : Fin q) (j : Fin r) =>
        (chartD y • cayleyG (chartZ y) (chartU τ A y)) i j)
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.pi fun _ =>
          (0 : ChartSpace r q n →L[ℝ] ℝ)) p0 :=
      hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => by
        simpa using hasFDerivAt_matrix_entry hdzs_mat i j
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  -- 2. Derivative of X_s is 0
  have hdXs_mat : HasFDerivAt (fun y : ChartSpace r q n =>
      chartD y • ((2 : ℝ) • ((chartB y)⁻¹ * chartX y * A) - (2 : ℝ) • chartX y +
        chartU τ A y * ((chartD y • chartP y) * chartF y) -
        cayleyKr (chartZ y) (chartU τ A y) * chartX y))
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin r) (Fin n) ℝ) p0 := by
    have hinner_d : DifferentiableAt ℝ (fun y : ChartSpace r q n =>
        (2 : ℝ) • ((chartB y)⁻¹ * chartX y * A) - (2 : ℝ) • chartX y +
        chartU τ A y * ((chartD y • chartP y) * chartF y) -
        cayleyKr (chartZ y) (chartU τ A y) * chartX y) p0 := by
      have h1 := (contDiffAt_matrix_mul (contDiffAt_matrix_mul hBinvcd hXcd)
        (contDiffAt_const (c := A))).const_smul (2 : ℝ)
      have h2 := hXcd.const_smul (2 : ℝ)
      have h3 := contDiffAt_matrix_mul hUcd (contDiffAt_matrix_mul (hDcd.smul hPcd) hFcd)
      have h4 := contDiffAt_matrix_mul hKrcd hXcd
      exact (((h1.sub h2).add h3).sub h4).differentiableAt (by norm_num)
    have hinner0 : (2 : ℝ) • ((chartB p0)⁻¹ * chartX p0 * A) - (2 : ℝ) • chartX p0 +
        chartU τ A p0 * ((chartD p0 • chartP p0) * chartF p0) -
        cayleyKr (chartZ p0) (chartU τ A p0) * chartX p0 = 0 := by
      rw [hB0, hX0, hKr0, hU0, Matrix.zero_mul, Matrix.zero_mul, add_zero, sub_zero, hXeq]
    exact hasFDerivAt_smul_zero_both hDd hinner_d hD0 hinner0
  have hdXs : HasFDerivAt (fun y : ChartSpace r q n =>
      Matrix.of.symm (chartD y • ((2 : ℝ) • ((chartB y)⁻¹ * chartX y * A) - (2 : ℝ) • chartX y +
        chartU τ A y * ((chartD y • chartP y) * chartF y) -
        cayleyKr (chartZ y) (chartU τ A y) * chartX y)))
      (0 : ChartSpace r q n →L[ℝ] (Fin r → Fin n → ℝ)) p0 := by
    have hpi : HasFDerivAt (fun y (i : Fin r) (j : Fin n) =>
        (chartD y • ((2 : ℝ) • ((chartB y)⁻¹ * chartX y * A) - (2 : ℝ) • chartX y +
        chartU τ A y * ((chartD y • chartP y) * chartF y) -
        cayleyKr (chartZ y) (chartU τ A y) * chartX y)) i j)
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.pi fun _ =>
          (0 : ChartSpace r q n →L[ℝ] ℝ)) p0 :=
      hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => by
        simpa using hasFDerivAt_matrix_entry hdXs_mat i j
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  -- 3. Derivative of B_s is 0
  have hdBs_mat : HasFDerivAt (fun y : ChartSpace r q n =>
      chartD y • (τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartX y)ᵀ * (chartB y)⁻¹ - chartB y) +
        (chartB y * cayleyKr (chartZ y) (chartU τ A y) -
          cayleyKr (chartZ y) (chartU τ A y) * chartB y)))
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin r) (Fin r) ℝ) p0 := by
    have hinner_d : DifferentiableAt ℝ (fun y : ChartSpace r q n =>
        τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartX y)ᵀ * (chartB y)⁻¹ - chartB y) +
        (chartB y * cayleyKr (chartZ y) (chartU τ A y) -
          cayleyKr (chartZ y) (chartU τ A y) * chartB y)) p0 := by
      have h1 := ((contDiffAt_matrix_mul
          (contDiffAt_matrix_mul
            (contDiffAt_matrix_mul (contDiffAt_matrix_mul hBinvcd hXcd) (contDiffAt_const (c := A)))
            (contDiffAt_matrix_transpose hXcd)) hBinvcd).sub hBcd).const_smul τ⁻¹
      have h2 := (contDiffAt_matrix_mul hBcd hKrcd).sub (contDiffAt_matrix_mul hKrcd hBcd)
      exact (h1.add h2).differentiableAt (by norm_num)
    have hinner0 : τ⁻¹ • ((chartB p0)⁻¹ * chartX p0 * A * (chartX p0)ᵀ * (chartB p0)⁻¹ - chartB p0) +
        (chartB p0 * cayleyKr (chartZ p0) (chartU τ A p0) -
          cayleyKr (chartZ p0) (chartU τ A p0) * chartB p0) = 0 := by
      rw [hB0, hX0, hKr0, Matrix.mul_zero, Matrix.zero_mul, sub_self, add_zero, hBeq, smul_zero]
    exact hasFDerivAt_smul_zero_both hDd hinner_d hD0 hinner0
  have hdBs : HasFDerivAt (fun y : ChartSpace r q n =>
      HebbianPhysicalPullback.upper (chartD y •
        (τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartX y)ᵀ * (chartB y)⁻¹ - chartB y) +
        (chartB y * cayleyKr (chartZ y) (chartU τ A y) -
          cayleyKr (chartZ y) (chartU τ A y) * chartB y))))
      (0 : ChartSpace r q n →L[ℝ] (UT r → ℝ)) p0 := by
    have hpi : HasFDerivAt (fun y (ij : UT r) =>
        (chartD y • (τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartX y)ᵀ * (chartB y)⁻¹ - chartB y) +
        (chartB y * cayleyKr (chartZ y) (chartU τ A y) -
          cayleyKr (chartZ y) (chartU τ A y) * chartB y))) ij.1.1 ij.1.2)
        (ContinuousLinearMap.pi fun _ => (0 : ChartSpace r q n →L[ℝ] ℝ)) p0 :=
      hasFDerivAt_pi.mpr fun ij => by
        simpa using hasFDerivAt_matrix_entry hdBs_mat ij.1.1 ij.1.2
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  -- 4. Derivative of P_s is 0
  have hdPs_mat : HasFDerivAt (fun y : ChartSpace r q n =>
      τ⁻¹ • (chartF y * A * (chartF y)ᵀ - (chartF y * A * (chartF y)ᵀ).trace • chartP y) +
        chartD y • (chartP y * cayleyKq (chartZ y) (chartU τ A y) -
          cayleyKq (chartZ y) (chartU τ A y) * chartP y))
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin q) ℝ) p0 := by
    have htrP : HasFDerivAt (fun y : ChartSpace r q n =>
        (chartF y * A * (chartF y)ᵀ).trace • chartP y)
        (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin q) ℝ) p0 := by
      have h := hJtrd0.smul hPd.hasFDerivAt
      apply h.congr_fderiv
      apply ContinuousLinearMap.ext
      intro v
      ext i j
      simp [hJ0]
      rfl
    have h1 : HasFDerivAt (fun y : ChartSpace r q n =>
        τ⁻¹ • (chartF y * A * (chartF y)ᵀ - (chartF y * A * (chartF y)ᵀ).trace • chartP y))
        (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin q) ℝ) p0 :=
      ((hJd0.sub htrP).const_smul τ⁻¹).congr_fderiv
        (ContinuousLinearMap.ext fun _ => by
          change τ⁻¹ • ((0 : Matrix (Fin q) (Fin q) ℝ) - 0) = 0
          simp)
    have hcomm_d : DifferentiableAt ℝ (fun y : ChartSpace r q n =>
        chartP y * cayleyKq (chartZ y) (chartU τ A y) -
          cayleyKq (chartZ y) (chartU τ A y) * chartP y) p0 :=
      ((contDiffAt_matrix_mul hPcd hKqcd).sub (contDiffAt_matrix_mul hKqcd hPcd)).differentiableAt
        (by norm_num)
    have hcomm0 : chartP p0 * cayleyKq (chartZ p0) (chartU τ A p0) -
        cayleyKq (chartZ p0) (chartU τ A p0) * chartP p0 = 0 := by
      rw [hKq0, Matrix.mul_zero, Matrix.zero_mul, sub_self]
    have h2 := hasFDerivAt_smul_zero_both hDd hcomm_d hD0 hcomm0
    exact (h1.add h2).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by
        change (0 : Matrix (Fin q) (Fin q) ℝ) + 0 = 0
        simp)
  have hdPs : HasFDerivAt (fun y : ChartSpace r q n =>
      upperTraceFree (τ⁻¹ • (chartF y * A * (chartF y)ᵀ -
        (chartF y * A * (chartF y)ᵀ).trace • chartP y) +
        chartD y • (chartP y * cayleyKq (chartZ y) (chartU τ A y) -
          cayleyKq (chartZ y) (chartU τ A y) * chartP y)))
      (0 : ChartSpace r q n →L[ℝ] (TraceFreeUT q → ℝ)) p0 := by
    have hpi : HasFDerivAt (fun y (ij : TraceFreeUT q) =>
        (τ⁻¹ • (chartF y * A * (chartF y)ᵀ - (chartF y * A * (chartF y)ᵀ).trace • chartP y) +
        chartD y • (chartP y * cayleyKq (chartZ y) (chartU τ A y) -
          cayleyKq (chartZ y) (chartU τ A y) * chartP y)) ij.1.1.1 ij.1.1.2)
        (ContinuousLinearMap.pi fun _ => (0 : ChartSpace r q n →L[ℝ] ℝ)) p0 :=
      hasFDerivAt_pi.mpr fun ij => by
        simpa using hasFDerivAt_matrix_entry hdPs_mat ij.1.1.1 ij.1.1.2
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  -- 5. Derivative of d_s is 0
  have hdds : HasFDerivAt (fun y : ChartSpace r q n =>
      chartD y * ((chartF y * A * (chartF y)ᵀ).trace - chartD y) * τ⁻¹)
      (0 : ChartSpace r q n →L[ℝ] ℝ) p0 := by
    have hmul : HasFDerivAt (fun y : ChartSpace r q n =>
        chartD y * ((chartF y * A * (chartF y)ᵀ).trace - chartD y))
        (0 : ChartSpace r q n →L[ℝ] ℝ) p0 := by
      have hdiff_d := (hJtrcd.sub hDcd).differentiableAt (by norm_num)
      have hdiff0 : (chartF p0 * A * (chartF p0)ᵀ).trace - chartD p0 = 0 := by
        simp [hJ0, hD0]
      apply (hDd.hasFDerivAt.mul hdiff_d.hasFDerivAt).congr_fderiv
      apply ContinuousLinearMap.ext
      intro v
      change chartD p0 * fderiv ℝ (fun y => (chartF y * A * (chartF y)ᵀ).trace - chartD y) p0 v +
        ((chartF p0 * A * (chartF p0)ᵀ).trace - chartD p0) * fderiv ℝ chartD p0 v = 0
      rw [hdiff0, hD0]
      ring
    exact (hmul.mul_const τ⁻¹).congr_fderiv (by simp)
  -- 6. Derivative of U and f_s
  let dF : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v => Matrix.of v.2
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : ChartSpace r q n →ₗ[ℝ] Matrix (Fin q) (Fin n) ℝ)
  have hdF : HasFDerivAt (chartF (r := r) (q := q) (n := n)) dF p0 := hasFDerivAt_chartF p0
  have hdY : HasFDerivAt
      (fun y : ChartSpace r q n => τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartF y)ᵀ))
      (τ⁻¹ • ((mulLeftCLM (BStar⁻¹ * XStar * A)).comp (transposeCLM.comp dF))) p0 := by
    have hleft_d : DifferentiableAt ℝ (fun y : ChartSpace r q n => (chartB y)⁻¹ * chartX y * A) p0 :=
      (contDiffAt_matrix_mul (contDiffAt_matrix_mul hBinvcd hXcd)
        (contDiffAt_const (c := A))).differentiableAt (by norm_num)
    have hFTd := hasFDerivAt_matrix_transpose hdF
    have hmul := hasFDerivAt_matrix_mul_zero_right hleft_d hFTd (by simp [hF0])
    have hleft0 : (chartB p0)⁻¹ * chartX p0 * A = BStar⁻¹ * XStar * A := by rw [hB0, hX0]
    rw [hleft0] at hmul
    exact hmul.const_smul τ⁻¹
  let dU : ChartSpace r q n →L[ℝ] Matrix (Fin r) (Fin q) ℝ :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v => τ⁻¹ • (BStar⁻¹ * (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ))
         map_add' := fun x y => by
           change τ⁻¹ • (BStar⁻¹ * (BStar⁻¹ * XStar * A * (Matrix.of x.2 + Matrix.of y.2)ᵀ)) = _
           rw [Matrix.transpose_add, Matrix.mul_add, Matrix.mul_add, smul_add]
         map_smul' := fun c x => by
           change τ⁻¹ • (BStar⁻¹ * (BStar⁻¹ * XStar * A * (c • Matrix.of x.2)ᵀ)) = _
           rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.mul_smul, smul_comm]
           rfl } :
        ChartSpace r q n →ₗ[ℝ] Matrix (Fin r) (Fin q) ℝ)
  have hdU : HasFDerivAt (chartU τ A) dU p0 := by
    have huS : IsUnit (sylvesterMat (chartB p0) (chartD p0 • chartP p0)) := by
      rw [hD0, zero_smul, hB0]
      exact sylvesterMat_zero_isUnit hB.isUnit
    have hSinv_d : DifferentiableAt ℝ
        (fun y : ChartSpace r q n => (sylvesterMat (chartB y) (chartD y • chartP y))⁻¹) p0 :=
      (contDiffAt_matrix_inv
        (contDiffAt_sylvesterMat hBcd (hDcd.smul hPcd)) huS).differentiableAt (by norm_num)
    let toVec : Matrix (Fin r) (Fin q) ℝ →L[ℝ] (Fin r × Fin q → ℝ) :=
      LinearMap.toContinuousLinearMap
        ({ toFun := fun M p => M p.1 p.2
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          Matrix (Fin r) (Fin q) ℝ →ₗ[ℝ] (Fin r × Fin q → ℝ))
    have hdYv : HasFDerivAt
        (fun y : ChartSpace r q n =>
          toVec (τ⁻¹ • ((chartB y)⁻¹ * chartX y * A * (chartF y)ᵀ)))
        (toVec.comp (τ⁻¹ • ((mulLeftCLM (BStar⁻¹ * XStar * A)).comp (transposeCLM.comp dF)))) p0 :=
      toVec.hasFDerivAt.comp p0 hdY
    have hYv0 : toVec (τ⁻¹ • ((chartB p0)⁻¹ * chartX p0 * A * (chartF p0)ᵀ)) = 0 := by
      funext p
      simp [toVec, hF0]
    have hmv := hasFDerivAt_matrix_mulVec_zero_right hSinv_d hdYv hYv0
    apply hasFDerivAt_matrix_of_entries
    intro i j
    have hij := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r × Fin q => ℝ) (i, j)).hasFDerivAt).comp p0 hmv
    apply hij.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    have hSinv0 : (sylvesterMat (chartB p0) (chartD p0 • chartP p0))⁻¹ =
        sylvesterMat (q := q) BStar⁻¹ 0 := by
      rw [hD0, zero_smul, hB0, sylvesterMat_zero_inv hB.isUnit]
    have hcalc : ((sylvesterMat (chartB p0) (chartD p0 • chartP p0))⁻¹ *ᵥ
        toVec (τ⁻¹ • (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ))) (i, j) =
        (BStar⁻¹ * (τ⁻¹ • (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ))) i j := by
      have hs := sylvesterSolve_zero hB.isUnit (τ⁻¹ • (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ))
      have hij' := congrFun (congrFun hs i) j
      rw [sylvesterSolve, sylvesterMat_zero_inv hB.isUnit] at hij'
      rw [hSinv0]
      exact hij'
    change ((sylvesterMat (chartB p0) (chartD p0 • chartP p0))⁻¹ *ᵥ
        toVec (τ⁻¹ • (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ))) (i, j) =
        (τ⁻¹ • (BStar⁻¹ * (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ))) i j
    rw [hcalc, Matrix.mul_smul]
  -- Now differentiate the inner part of f_s: g(y) = 2 f A - Uᵀ X - τ⁻¹ (J f)
  have hd_2fA : HasFDerivAt (fun y : ChartSpace r q n => (2 : ℝ) • (chartF y * A))
      ((2 : ℝ) • ((mulRightCLM A).comp dF)) p0 :=
    ((mulRightCLM A).hasFDerivAt.comp p0 hdF).const_smul (2 : ℝ)
  have hd_UTX : HasFDerivAt (fun y : ChartSpace r q n => (chartU τ A y)ᵀ * chartX y)
      ((mulRightCLM XStar).comp (transposeCLM.comp dU)) p0 := by
    have h := hasFDerivAt_matrix_mul_zero_left (hasFDerivAt_matrix_transpose hdU) hXd (by simp [hU0])
    rwa [hX0] at h
  have hd_Jf : HasFDerivAt (fun y : ChartSpace r q n =>
      τ⁻¹ • (chartF y * A * (chartF y)ᵀ * chartF y))
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin n) ℝ) p0 := by
    have h := hasFDerivAt_matrix_mul_zero_both (hJcd.differentiableAt (by norm_num)) hFd hJ0 hF0
    exact (h.const_smul τ⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by
        change τ⁻¹ • (0 : Matrix (Fin q) (Fin n) ℝ) = 0
        simp)
  have hdg : HasFDerivAt (fun y : ChartSpace r q n =>
      (2 : ℝ) • (chartF y * A) - (chartU τ A y)ᵀ * chartX y -
        τ⁻¹ • (chartF y * A * (chartF y)ᵀ * chartF y))
      (((2 : ℝ) • ((mulRightCLM A).comp dF)) - ((mulRightCLM XStar).comp (transposeCLM.comp dU)) - 0) p0 :=
    (hd_2fA.sub hd_UTX).sub hd_Jf
  have hg0 : (2 : ℝ) • (chartF p0 * A) - (chartU τ A p0)ᵀ * chartX p0 -
      τ⁻¹ • (chartF p0 * A * (chartF p0)ᵀ * chartF p0) = 0 := by
    simp [hF0, hU0]
  have hd_term1 := hasFDerivAt_matrix_mul_zero_right hPinvd hdg hg0
  have hd_term2 : HasFDerivAt (fun y : ChartSpace r q n =>
      (τ⁻¹ - (2 : ℝ)) • (chartD y • chartF y))
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin n) ℝ) p0 :=
    ((hasFDerivAt_smul_zero_both hDd hFd hD0 hF0).const_smul (τ⁻¹ - (2 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by
        change (τ⁻¹ - (2 : ℝ)) • (0 : Matrix (Fin q) (Fin n) ℝ) = 0
        simp)
  have hd_term3 : HasFDerivAt (fun y : ChartSpace r q n =>
      chartD y • (cayleyKq (chartZ y) (chartU τ A y) * chartF y))
      (0 : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin n) ℝ) p0 :=
    hasFDerivAt_smul_zero_both hDd
      ((contDiffAt_matrix_mul hKqcd hFcd).differentiableAt (by norm_num)) hD0 (by simp [hF0])
  let fastCLM : ChartSpace r q n →L[ℝ] Matrix (Fin q) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v : ChartSpace r q n => fastBlock τ A proj PStar (Matrix.of v.2)
         map_add' := fun x y => by
           change fastBlock τ A proj PStar (Matrix.of x.2 + Matrix.of y.2) = _
           rw [map_add]
         map_smul' := fun c x => by
           change fastBlock τ A proj PStar (c • Matrix.of x.2) = _
           rw [map_smul]
           rfl } : ChartSpace r q n →ₗ[ℝ] Matrix (Fin q) (Fin n) ℝ)
  have hdfs_mat : HasFDerivAt (fun y : ChartSpace r q n =>
      (chartP y)⁻¹ * ((2 : ℝ) • (chartF y * A) - (chartU τ A y)ᵀ * chartX y -
        τ⁻¹ • (chartF y * A * (chartF y)ᵀ * chartF y)) +
        (τ⁻¹ - (2 : ℝ)) • (chartD y • chartF y) -
        chartD y • (cayleyKq (chartZ y) (chartU τ A y) * chartF y)) fastCLM p0 := by
    have hsum := (hd_term1.add hd_term2).sub hd_term3
    apply hsum.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    have hAsym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
    have hUTX : (dU v)ᵀ * XStar = τ⁻¹ • (Matrix.of v.2 * (A * proj)) := by
      change (τ⁻¹ • (BStar⁻¹ * (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ)))ᵀ * XStar = _
      rw [Matrix.transpose_smul, Matrix.smul_mul]
      congr 1
      calc (BStar⁻¹ * (BStar⁻¹ * XStar * A * (Matrix.of v.2)ᵀ))ᵀ * XStar
          = Matrix.of v.2 * Aᵀ * XStarᵀ * (BStar⁻¹)ᵀ * (BStar⁻¹)ᵀ * XStar := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Matrix.of v.2 * A * (XStarᵀ * BStar⁻¹) * (BStar⁻¹ * XStar) := by
            rw [hAsym, hBinvSym]; simp only [Matrix.mul_assoc]
        _ = Matrix.of v.2 * (A * proj) := by
            rw [← hFT]; simp only [proj, FStar, Matrix.mul_assoc]
    have hinner : (2 : ℝ) • (Matrix.of v.2 * A) - (dU v)ᵀ * XStar =
        Matrix.of v.2 * ((2 : ℝ) • A - τ⁻¹ • (A * proj)) := by
      rw [hUTX, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
    have hfull : (chartP p0)⁻¹ * ((2 : ℝ) • (Matrix.of v.2 * A) - (dU v)ᵀ * XStar) =
        fastBlock τ A proj PStar (Matrix.of v.2) := by
      rw [hP0, hinner, ← Matrix.mul_assoc]
      rfl
    change (chartP p0)⁻¹ * ((2 : ℝ) • (Matrix.of v.2 * A) - (dU v)ᵀ * XStar - 0) + 0 - 0 =
      fastBlock τ A proj PStar (Matrix.of v.2)
    simpa only [sub_zero, add_zero] using hfull
  have hdfs : HasFDerivAt (fun y : ChartSpace r q n =>
      Matrix.of.symm ((chartP y)⁻¹ * ((2 : ℝ) • (chartF y * A) - (chartU τ A y)ᵀ * chartX y -
        τ⁻¹ • (chartF y * A * (chartF y)ᵀ * chartF y)) +
        (τ⁻¹ - (2 : ℝ)) • (chartD y • chartF y) -
        chartD y • (cayleyKq (chartZ y) (chartU τ A y) * chartF y)))
      ((ContinuousLinearMap.snd ℝ (ChartBase r q n) (Fin q → Fin n → ℝ)).comp
        (bdryLinearization τ A proj PStar)) p0 := by
    have hpi : HasFDerivAt (fun y (i : Fin q) (j : Fin n) =>
        ((chartP y)⁻¹ * ((2 : ℝ) • (chartF y * A) - (chartU τ A y)ᵀ * chartX y -
        τ⁻¹ • (chartF y * A * (chartF y)ᵀ * chartF y)) +
        (τ⁻¹ - (2 : ℝ)) • (chartD y • chartF y) -
        chartD y • (cayleyKq (chartZ y) (chartU τ A y) * chartF y)) i j)
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
          ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp fastCLM) p0 :=
      hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => hasFDerivAt_matrix_entry hdfs_mat i j
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hprod := (hdzs.prodMk (hdXs.prodMk (hdBs.prodMk (hdPs.prodMk hdds)))).prodMk hdfs
  exact hprod.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- The physical Cayley chart reconstruction map `chartToPhys` is globally `C¹`
on the entire chart space `ChartSpace r q n`. -/
theorem chartToPhys_contDiff {r q n : ℕ} (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ) :
    ContDiff ℝ 1 (chartToPhys (r := r) (q := q) (n := n) Q0) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hZ := contDiffAt_chartZ p
  have hX := contDiffAt_chartX p
  have hB := contDiffAt_chartB p
  have hP := contDiffAt_chartP p
  have hD := contDiffAt_chartD p
  have hF := contDiffAt_chartF p
  have hK : ContDiffAt ℝ 1 (fun y : ChartSpace r q n => skewBlock (chartZ y)) p := by
    apply contDiffAt_matrix_of_entries
    intro i j
    cases i <;> cases j
    · simp only [skewBlock, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
      exact contDiffAt_const
    · simp only [skewBlock, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.transpose_apply]
      exact (contDiffAt_matrix_entry hZ _ _).neg
    · simp only [skewBlock, Matrix.fromBlocks_apply₂₁]
      exact contDiffAt_matrix_entry hZ _ _
    · simp only [skewBlock, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      exact contDiffAt_const
  have hQblk : ContDiffAt ℝ 1 (fun y : ChartSpace r q n => cayleyBlock (chartZ y)) p :=
    contDiffAt_matrix_mul (contDiffAt_const.add hK)
      (contDiffAt_matrix_inv (contDiffAt_const.sub hK) (one_sub_skewBlock_isUnit (chartZ p)))
  have hQ : ContDiffAt ℝ 1 (fun y : ChartSpace r q n => chartFrame Q0 (chartZ y)) p :=
    contDiffAt_matrix_mul contDiffAt_const
      (contDiffAt_matrix_of_entries fun i j =>
        contDiffAt_matrix_entry hQblk (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  have hMblk : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      (Matrix.fromBlocks (chartB y) 0 0 (chartD y • chartP y)).reindex
        finSumFinEquiv finSumFinEquiv) p := by
    apply contDiffAt_matrix_of_entries
    intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i1 | i2 <;> rcases finSumFinEquiv.symm j with j1 | j2
    · exact contDiffAt_matrix_entry hB i1 j1
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_matrix_entry (hD.smul hP) i2 j2
  have hWblk : ContDiffAt ℝ 1 (fun y : ChartSpace r q n =>
      (Matrix.fromRows (chartX y) ((chartD y • chartP y) * chartF y)).reindex
        finSumFinEquiv (Equiv.refl (Fin n))) p := by
    apply contDiffAt_matrix_of_entries
    intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    rcases finSumFinEquiv.symm i with i1 | i2
    · exact contDiffAt_matrix_entry hX i1 j
    · exact contDiffAt_matrix_entry (contDiffAt_matrix_mul (hD.smul hP) hF) i2 j
  have hM := contDiffAt_matrix_mul (contDiffAt_matrix_mul hQ hMblk) (contDiffAt_matrix_transpose hQ)
  have hW := contDiffAt_matrix_mul hQ hWblk
  refine ContDiffAt.prodMk ?_ ?_
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_matrix_entry hW i j
  · exact contDiffAt_pi.mpr fun ij => contDiffAt_matrix_entry hM ij.1.1 ij.1.2

end SmoothMatrixCalculus

/-- Because `ChartSpace r q n` and `State (r + q) n` have equal finite dimension
and `chartToPhys` is globally `C¹`, every Lebesgue-null subset of the chart maps
to a Lebesgue-null subset of the physical state space `State (r + q) n`. -/
theorem chartToPhys_null_image {r q n : ℕ} (hq : 0 < q)
    (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ)
    {S : Set (ChartSpace r q n)} (hS : volume S = 0) :
    volume (chartToPhys Q0 '' S) = 0 := by
  have _ : BorelSpace (ChartSpace r q n) := chartSpace_borelSpace
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ChartSpace r q n)) :=
    chart_volume_haar (r := r) (q := q) (n := n)
  have _ : Measure.IsAddHaarMeasure (volume : Measure (HebbianPhysicalPullback.State (r + q) n)) :=
    official_volume_haar (k := r + q) (n := n)
  have hdim : Module.finrank ℝ (ChartSpace r q n) =
      Module.finrank ℝ (HebbianPhysicalPullback.State (r + q) n) :=
    chartSpace_finrank_eq_state hq
  have hcd := chartToPhys_contDiff (r := r) (q := q) (n := n) Q0
  have hcover : chartToPhys Q0 '' S ⊆
      ⋃ m : ℕ, chartToPhys Q0 '' (S ∩ Metric.closedBall 0 (m : ℝ)) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.mpr ⟨m, x, ⟨hx, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hm
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro m
  have hloc : LocallyLipschitzOn (Metric.closedBall (0 : ChartSpace r q n) (m : ℝ))
      (chartToPhys Q0) := by
    intro x _
    obtain ⟨L, V, hV, hlip⟩ := (hcd.contDiffAt (x := x)).exists_lipschitzOnWith
    exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hlip⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 (m : ℝ))
  let T : Set (ChartSpace r q n) := S ∩ Metric.closedBall 0 (m : ℝ)
  have hTnull : volume T = 0 := measure_mono_null inter_subset_left hS
  have hKT : LipschitzOnWith K (chartToPhys Q0) T := hK.mono inter_subset_right
  exact null_lipschitz_image_between volume volume hdim hTnull hKT

/-- Local trapping null-set theorem for the explicit fast-time boundary vector field
`fastField` at any mixed-rank boundary equilibrium `(X_*, B_*, P_*)` with
`0 < q`, `r < n`, and `0 < τ < 1 / 2`. -/
theorem fastField_local_trapped_null {r q n : ℕ} {τ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {XStar : Matrix (Fin r) (Fin n) ℝ} {BStar : Matrix (Fin r) (Fin r) ℝ}
    {PStar : Matrix (Fin q) (Fin q) ℝ}
    (hq : 0 < q) (hrn : r < n) (hτ0 : 0 < τ) (hτ : τ < 1 / 2)
    (hA : A.PosDef) (hB : BStar.PosDef) (hP : PStar.PosDef) (hPtr : PStar.trace = 1)
    (hFF : (BStar⁻¹ * XStar) * (BStar⁻¹ * XStar)ᵀ = 1)
    (hFA : (BStar⁻¹ * XStar) * A = BStar * (BStar⁻¹ * XStar)) :
    ∃ R > 0, volume (chartTrapped (fastField τ A) (Metric.ball (eqPoint XStar BStar PStar) R)) = 0 := by
  let FStar := BStar⁻¹ * XStar
  let proj := FStarᵀ * FStar
  have hs : proj.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change (FStarᵀ * FStar)ᵀ = FStarᵀ * FStar
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hi : proj * proj = proj := by
    dsimp only [proj]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc FStar, hFF, Matrix.one_mul]
  have hFt : A * FStarᵀ = FStarᵀ * BStar := by
    have hFA' : FStar * A = BStar * FStar := hFA
    have h := congrArg Matrix.transpose hFA'
    simp only [Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq] at h
    exact h
  have hc : Commute A proj := by
    show A * (FStarᵀ * FStar) = (FStarᵀ * FStar) * A
    rw [← Matrix.mul_assoc, hFt, Matrix.mul_assoc, ← hFA, ← Matrix.mul_assoc]
  have hrank : proj.rank < n :=
    ((Matrix.rank_mul_le_right _ _).trans FStar.rank_le_height).trans_lt hrn
  have hderiv := fastField_hasStrictFDerivAt hq τ A hA hB hP hPtr hFF hFA
  exact boundary_chart_local_trapped_null hq hτ0 hτ hP hA hs hi hc hrank hderiv
    (fun _ => rfl) (fun _ => rfl)

/-- Combined physical boundary chart null-trapping theorem: at every mixed-rank
boundary equilibrium `(X_*, B_*, P_*)` with `0 < q`, `r < n`, `0 < τ < 1 / 2`,
there is an open chart ball `B(p_*, R)` whose forward-trapped set under `fastField`
is Lebesgue-null in `ChartSpace r q n`, and whose image under `chartToPhys Q0`
(in particular on the physical region `{d > 0}`) is Lebesgue-null in the official
physical state space `HebbianPhysicalPullback.State (r + q) n`. -/
theorem physical_boundary_chart_trap_null {r q n : ℕ} {τ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {XStar : Matrix (Fin r) (Fin n) ℝ} {BStar : Matrix (Fin r) (Fin r) ℝ}
    {PStar : Matrix (Fin q) (Fin q) ℝ}
    (Q0 : Matrix (Fin (r + q)) (Fin (r + q)) ℝ)
    (hq : 0 < q) (hrn : r < n) (hτ0 : 0 < τ) (hτ : τ < 1 / 2)
    (hA : A.PosDef) (hB : BStar.PosDef) (hP : PStar.PosDef) (hPtr : PStar.trace = 1)
    (hFF : (BStar⁻¹ * XStar) * (BStar⁻¹ * XStar)ᵀ = 1)
    (hFA : (BStar⁻¹ * XStar) * A = BStar * (BStar⁻¹ * XStar)) :
    ∃ R > 0,
      volume (chartTrapped (fastField τ A) (Metric.ball (eqPoint XStar BStar PStar) R)) = 0 ∧
      volume (chartToPhys Q0 ''
        (chartTrapped (fastField τ A) (Metric.ball (eqPoint XStar BStar PStar) R) ∩
          {p | 0 < chartD p})) = 0 := by
  obtain ⟨R, hR, hnull⟩ :=
    fastField_local_trapped_null hq hrn hτ0 hτ hA hB hP hPtr hFF hFA
  refine ⟨R, hR, hnull, ?_⟩
  exact chartToPhys_null_image hq Q0 (measure_mono_null inter_subset_left hnull)

end FastFieldAndPhysicalChart

end HebbianBoundaryChartTrap

