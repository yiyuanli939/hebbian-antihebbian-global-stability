import ClaudeHebbianBridges
import HebbianNonprincipalSaddle

/-! Convert a local positive-real-mode trapping theorem into saddle avoidance
with the official initial measure, without diagonalizing the entire Jacobian. -/
namespace HebbianPhysicalSaddleCriterion

open Matrix Set Filter MeasureTheory HebbianPhysicalPullback
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

/-- The physical vector field in the packed coordinates is strictly differentiable
on the positive-definite domain. -/
theorem packed_strict {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {p : State k n}
    (hp : (symOf p.2).PosDef) :
    HasStrictFDerivAt (field τ A) (fderiv ℝ (field τ A) p) p := by
  have hraw := HebbianUnstableMode.field_contDiffAt τ A 1 (z:=HebbianNonprincipalSaddle.unpack p) hp
  have h : ContDiffAt ℝ 1 (HebbianNonprincipalSaddle.pack ∘ HebbianPhysicalPath.field τ A ∘
      HebbianNonprincipalSaddle.unpack) p := HebbianNonprincipalSaddle.pack.contDiff.contDiffAt.comp p
        (hraw.comp p HebbianNonprincipalSaddle.unpack.contDiff.contDiffAt)
  exact h.hasStrictFDerivAt (by decide)

private theorem upper_sym {k : ℕ} (u : UT k → ℝ) : upper (symOf u) = u := by
  funext e
  simp [upper,symOf,e.2]

private theorem sym_upper {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ) (hN : N.PosDef) :
    symOf (upper N) = N := by
  ext i j
  by_cases h : i ≤ j
  · simp [upper,symOf,h]
  · simpa [upper,symOf,h] using congrFun (congrFun (isHermitian_iff_isSymm.mp hN.isHermitian).eq i) j

/-- A uniform recipe for a local trapping ball at a point of the physical space
with a real expanding mode suffices for the full saddle-avoidance proposition. -/
theorem saddle_of_mode_trapping
    (htrap : ∀ {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (p d : State k n) (γ : ℝ),
      HasStrictFDerivAt (field τ A) (fderiv ℝ (field τ A) p) p → d ≠ 0 → 0 < γ →
      fderiv ℝ (field τ A) p d = γ • d →
      ∃ R > 0, volume (trappedStates τ A (Metric.ball p R)) = 0) : ClaudeHebbianEndgame.SaddleAvoidance := by
  apply ClaudeHebbianBridges.saddleAvoidance_of_span
  intro n k _hk _hkn A hA c hdim τ hτ _hhalf
  let P : Set (State k n) := {p | (symOf p.2).PosDef ∧
    rhsW A (Matrix.of p.1) (symOf p.2) = 0 ∧ rhsM τ A (Matrix.of p.1) (symOf p.2) = 0 ∧
    Submodule.span ℝ (Set.range fun i => ((symOf p.2)⁻¹ * Matrix.of p.1) i) ≠ topSpace A c}
  have ht (p : State k n) (hp : p ∈ P) : ∃ S : Set (State k n), IsOpen S ∧ p ∈ S ∧
      volume (trappedStates τ A S) = 0 := by
    obtain ⟨hN,hw,hm,hwrong⟩ := hp
    obtain ⟨d,γ,hd,_,hγ,he⟩ := HebbianNonprincipalSaddle.nonprincipal_packed_jacobian
      hτ.ne' hA hN hw hm hdim hwrong
    have hep : fderiv ℝ (field τ A) p d = γ • d := by
      simpa only [upper_sym,Equiv.symm_apply_apply,Prod.mk.eta] using he
    obtain ⟨R,hR,hz⟩ := htrap τ A p d γ (packed_strict τ A hN) hd hγ hep
    exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hR,hz⟩
  obtain ⟨Z,hZ,havoid⟩ := null_local_traps_exclude_limits τ A P ht
  refine ⟨Z,hZ,?_⟩
  intro W₀ u hu _ W M sol hW hM Wst Mst hlim hp
  by_contra hwrong
  obtain ⟨eW,eM⟩ := ClaudeHebbianEndgame.limit_is_equilibrium sol hlim hp
  let p : State k n := (Wst,upper (Matrix.of Mst))
  have hmp : symOf p.2 = Matrix.of Mst := sym_upper _ hp
  have hmem : p ∈ P := by
    change (symOf p.2).PosDef ∧ rhsW A (Matrix.of Wst) (symOf p.2) = 0 ∧
      rhsM τ A (Matrix.of Wst) (symOf p.2) = 0 ∧ _
    rw [hmp]
    exact ⟨hp,eW,eM,hwrong⟩
  have hl : Tendsto (state W M) atTop (𝓝 p) :=
    (HebbianNonprincipalSaddle.pack.continuous.tendsto (Wst,Mst)).comp hlim
  exact havoid (W₀,u) hu W M sol hW hM p hmem hl

end HebbianPhysicalSaddleCriterion
