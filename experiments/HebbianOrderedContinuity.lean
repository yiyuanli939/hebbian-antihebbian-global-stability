import HebbianOrderedMinmax
import HebbianOrderedBarrier

/-! Quantitative entrywise continuity of ordered real eigenvalues and the
official feedback eigenvalue path with its constant extension to t < 0. -/
namespace HebbianOrderedContinuity

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability HebbianOrderedMinmax
open scoped Topology

variable {k n : ℕ}

/-- Bounding the entrywise change also bounds every ordered eigenvalue change. -/
theorem abs_ordered_sub_le {X Y : Matrix (Fin k) (Fin k) ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (i : Fin k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ j l, |X j l-Y j l| ≤ δ) :
    |ordered hX i-ordered hY i| ≤ (k:ℝ)*δ := by
  have hb (v : Fin k → ℝ) := HebbianOrderedBarrier.abs_quad_le (X-Y) hδ hD v
  simp only [Matrix.sub_mulVec,dotProduct_sub] at hb
  have h₁ := ordered_le_add_of_form_le hY hX i (c := (k:ℝ)*δ)
    (fun v => by linarith only [(abs_le.mp (hb v)).2])
  have h₂ := ordered_le_add_of_form_le hX hY i (c := (k:ℝ)*δ)
    (fun v => by linarith only [(abs_le.mp (hb v)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Along a family with continuous entries, eigenvalue collisions preserve
the continuity of every ordered eigenvalue. -/
theorem continuous_ordered {S : Type*} [TopologicalSpace S]
    {M : S → Matrix (Fin k) (Fin k) ℝ} (hM : ∀ s, (M s).IsHermitian)
    (hentry : ∀ j l, Continuous (fun s => M s j l)) (i : Fin k) :
    Continuous (fun s => ordered (hM s) i) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/((k:ℝ)+1)
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hδ : 0 < δ := div_pos hε hk
  have he : ∀ᶠ y in 𝓝 x, ∀ j l, |M y j l-M x j l| ≤ δ := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro l
    filter_upwards [(Metric.tendsto_nhds.mp (hentry j l).continuousAt) δ hδ] with y hy
    exact (show |M y j l-M x j l| < δ by simpa only [Real.dist_eq] using hy).le
  filter_upwards [he] with y hy
  rw [Real.dist_eq]
  apply (abs_ordered_sub_le (hM y) (hM x) i hδ.le hy).trans_lt
  have heq : ((k:ℝ)+1)*δ=ε := by dsimp [δ]; field_simp
  linarith only [heq,hδ]

/-- The ordered eigenvalues of a physical feedback path, clamped to its
initial value on negative times. -/
noncomputable def physicalOrdered {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (i : Fin k) (t : ℝ) : ℝ :=
  ordered (sol (max t 0) (le_max_right t 0)).1.isHermitian i

theorem physicalOrdered_of_nonneg {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    physicalOrdered sol i t = ordered (sol t ht).1.isHermitian i := by
  simp only [physicalOrdered,max_eq_left ht]

theorem continuous_physicalOrdered {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (i : Fin k) : Continuous (physicalOrdered sol i) := by
  have hM : ContinuousOn M (Ici 0) := fun t ht => (sol t ht).2.2.continuousWithinAt
  have hcl : Continuous (fun t : ℝ => M (max t 0)) := continuousOn_univ.mp
    (hM.comp (continuous_id.max continuous_const).continuousOn (fun t _ => le_max_right t 0))
  apply continuous_ordered (M:=fun t => Matrix.of (M (max t 0)))
    (fun t => (sol (max t 0) (le_max_right t 0)).1.isHermitian)
  intro j l
  exact continuous_pi_iff.mp (continuous_pi_iff.mp hcl j) l

#print axioms abs_ordered_sub_le
#print axioms continuous_ordered
#print axioms physicalOrdered_of_nonneg
#print axioms continuous_physicalOrdered

end HebbianOrderedContinuity
