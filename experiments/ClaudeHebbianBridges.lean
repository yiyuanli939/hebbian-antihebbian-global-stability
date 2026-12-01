import ClaudeHebbianEndgame

/-!
# Adapters for the endgame interface (Claude, 2026-12-01)

`ClaudeHebbianEndgame.main_of_parts` asks for three hypotheses. The modules that prove the
dynamical parts state them in slightly different shapes. This file supplies the conversions,
so that either shape can be plugged into the final assembly.

* `gap_of_span_eq_topSpace`: at an equilibrium, the official conclusion
  `span (rows F) = topSpace A c` implies the spectral form `M - c • 1` positive definite.
  Together with `ClaudeHebbianEndgame.span_rows_eq_topSpace` the two forms are equivalent.
* `saddleAvoidance_of_span`: saddle avoidance stated with the row span (the form used by
  `HebbianNonprincipalSaddle`, where a nonprincipal equilibrium is one whose row span differs
  from `topSpace A c`) gives `ClaudeHebbianEndgame.SaddleAvoidance`.
* `posDef_limit_of_floor` and `interiorConvergence_of_weak`: a limit of a solution with an
  eventual floor has positive definite feedback, so interior convergence only has to produce
  a limit.
* `exists_null_of_ae`: turns an almost-everywhere statement into the explicit null set the
  official statement asks for.
* `main_of_weak_parts`: the official target from the three weakest forms.
-/

namespace ClaudeHebbianBridges

open Matrix Set Filter Topology MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability ClaudeHebbianEndgame

variable {k n : ℕ}

/-- A nonzero eigenvector of `A` lying in `topSpace A c` has eigenvalue above `c`. -/
theorem eigenvalue_gt_of_mem_topSpace {A : Matrix (Fin n) (Fin n) ℝ} {c μ : ℝ}
    {x : Fin n → ℝ} (hx : x ≠ 0) (hmem : x ∈ topSpace A c) (heig : A *ᵥ x = μ • x) :
    c < μ := by
  by_contra hlt
  have hdisj := (iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A))) μ
  have hxe : x ∈ Module.End.eigenspace (Matrix.toLin' A) μ := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact heig
  have hsub : topSpace A c ≤
      ⨆ (ν : ℝ) (_ : ν ≠ μ), Module.End.eigenspace (Matrix.toLin' A) ν := by
    unfold topSpace
    refine iSup_le fun ν => iSup_le fun hν => ?_
    exact le_iSup_of_le ν (le_iSup_of_le (fun h => hlt (h ▸ hν)) le_rfl)
  exact hx (Submodule.disjoint_def.mp hdisj x hxe (hsub hmem))

/-- At an equilibrium whose filter rows span `topSpace A c`, the whole feedback spectrum lies
above `c`. This is the converse of `ClaudeHebbianEndgame.span_rows_eq_topSpace`. -/
theorem gap_of_span_eq_topSpace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {F : Matrix (Fin k) (Fin n) ℝ}
    (hFA : F * A = M * F) (hFF : F * Fᵀ = 1) {c : ℝ}
    (hspan : Submodule.span ℝ (Set.range fun i => F i) = topSpace A c) :
    (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  classical
  have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM).eq
  have hN : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian :=
    hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  rw [hN.posDef_iff_eigenvalues_pos]
  intro i
  set w : Fin k → ℝ := ⇑(hN.eigenvectorBasis i) with hw
  have hw₀ : w ≠ 0 := by
    intro hz
    apply hN.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun hz j
  have hNw : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ w = hN.eigenvalues i • w :=
    hN.mulVec_eigenvectorBasis i
  have hMw : M *ᵥ w = (hN.eigenvalues i + c) • w := by
    have h : M *ᵥ w - c • w = hN.eigenvalues i • w := by
      rw [← hNw, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [add_smul, ← h]
    abel
  have hx₀ : w ᵥ* F ≠ 0 := by
    intro hz
    apply hw₀
    calc w = w ᵥ* (1 : Matrix (Fin k) (Fin k) ℝ) := (Matrix.vecMul_one w).symm
      _ = (w ᵥ* F) ᵥ* Fᵀ := by rw [Matrix.vecMul_vecMul, hFF]
      _ = 0 := by rw [hz, Matrix.zero_vecMul]
  have hxmem : w ᵥ* F ∈ topSpace A c := by
    rw [← hspan]
    have hsum : w ᵥ* F = ∑ j, w j • F j := by
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _
      (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hxeig : A *ᵥ (w ᵥ* F) = (hN.eigenvalues i + c) • (w ᵥ* F) := by
    calc A *ᵥ (w ᵥ* F) = Aᵀ *ᵥ (w ᵥ* F) := by rw [hAT]
      _ = (w ᵥ* F) ᵥ* A := Matrix.mulVec_transpose A _
      _ = w ᵥ* (F * A) := Matrix.vecMul_vecMul _ _ _
      _ = w ᵥ* (M * F) := by rw [hFA]
      _ = (w ᵥ* M) ᵥ* F := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (w ᵥ* Mᵀ) ᵥ* F := by rw [hMT]
      _ = (M *ᵥ w) ᵥ* F := by rw [Matrix.vecMul_transpose]
      _ = (hN.eigenvalues i + c) • (w ᵥ* F) := by rw [hMw, Matrix.smul_vecMul]
  have h := eigenvalue_gt_of_mem_topSpace hx₀ hxmem hxeig
  linarith

/-- At an equilibrium, the spectral form and the row-span form of principality agree. -/
theorem gap_iff_span_eq_topSpace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {F : Matrix (Fin k) (Fin n) ℝ}
    (hFA : F * A = M * F) (hFF : F * Fᵀ = 1) {c : ℝ}
    (hc : Module.finrank ℝ (topSpace A c) = k) :
    (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef ↔
      Submodule.span ℝ (Set.range fun i => F i) = topSpace A c :=
  ⟨fun h => span_rows_eq_topSpace hA hM hFA hFF h hc,
   fun h => gap_of_span_eq_topSpace hA hM hFA hFF h⟩

/-- A limit of a feedback path with an eventual uniform floor is positive definite. -/
theorem posDef_limit_of_floor {M : ℝ → Fin k → Fin k → ℝ} (hfloor : HasFloor M)
    {Mst : Fin k → Fin k → ℝ} (hlim : Tendsto M atTop (𝓝 Mst)) :
    (Matrix.of Mst).PosDef := by
  obtain ⟨ε, hε, T, -, hT⟩ := hfloor
  let g : (Fin k → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ :=
    fun m => Matrix.of m - ε • (1 : Matrix (Fin k) (Fin k) ℝ)
  have hof : Continuous (fun m : Fin k → Fin k → ℝ => (Matrix.of m : Matrix (Fin k) (Fin k) ℝ)) :=
    continuous_id
  have hg : Continuous g := hof.sub continuous_const
  have hev : ∀ᶠ t in atTop, (g (M t)).PosSemidef :=
    (eventually_ge_atTop T).mono fun t ht => hT t ht
  have hgl : Tendsto (fun t => g (M t)) atTop (𝓝 (g Mst)) := (hg.tendsto Mst).comp hlim
  have hps : (g Mst).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have h1 : Tendsto (fun t => (g (M t))ᴴ) atTop (𝓝 (g Mst)ᴴ) :=
        (hg.matrix_conjTranspose.tendsto Mst).comp hlim
      exact tendsto_nhds_unique_of_eventuallyEq h1 hgl (hev.mono fun t ht => ht.isHermitian)
    · intro x
      have hq : Continuous (fun m : Fin k → Fin k → ℝ => star x ⬝ᵥ (g m *ᵥ x)) :=
        continuous_const.dotProduct (hg.matrix_mulVec continuous_const)
      exact ge_of_tendsto ((hq.tendsto Mst).comp hlim)
        (hev.mono fun t ht => ht.dotProduct_mulVec_nonneg x)
  have he : ε • (1 : Matrix (Fin k) (Fin k) ℝ) + g Mst = Matrix.of Mst := by
    simp only [g]
    abel
  exact he ▸ ((Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).smul hε).add_posSemidef hps

/-- Interior convergence without the positivity clause: it follows from the floor. -/
def InteriorConvergenceWeak : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
    IsSolution τ A W M → HasFloor M →
    ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
      Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst))

theorem interiorConvergence_of_weak (h : InteriorConvergenceWeak) : InteriorConvergence := by
  intro n k hk hkn A hA c hc τ hτ hτ2 W M sol hfloor
  obtain ⟨Wst, Mst, hlim⟩ := h n k hk hkn A hA c hc τ hτ hτ2 W M sol hfloor
  have hM : Tendsto M atTop (𝓝 Mst) := (continuous_snd.tendsto (Wst, Mst)).comp hlim
  exact ⟨Wst, Mst, hlim, posDef_limit_of_floor hfloor hM⟩

/-- Saddle avoidance in the row-span form of the official conclusion. -/
def SaddleAvoidanceSpan : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∃ Z : Set (Init k n), volume Z = 0 ∧
    ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
    ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
      IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
      ∀ Wst : Fin k → Fin n → ℝ, ∀ Mst : Fin k → Fin k → ℝ,
        Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) → (Matrix.of Mst).PosDef →
        Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
          topSpace A c

theorem saddleAvoidance_of_span (h : SaddleAvoidanceSpan) : SaddleAvoidance := by
  intro n k hk hkn A hA c hc τ hτ hτ2
  obtain ⟨Z, hZ, s⟩ := h n k hk hkn A hA c hc τ hτ hτ2
  refine ⟨Z, hZ, ?_⟩
  intro W₀ u hu hpd W M sol hW hM Wst Mst hlim hMst
  obtain ⟨e1, e2⟩ := limit_is_equilibrium sol hlim hMst
  obtain ⟨hFA, hFF⟩ := equilibrium_filter hτ.ne' hMst e1 e2
  exact gap_of_span_eq_topSpace hA.isHermitian hMst.isHermitian hFA hFF
    (s W₀ u hu hpd W M sol hW hM Wst Mst hlim hMst)

/-- An almost-everywhere statement yields the explicit null set of the official statement. -/
theorem exists_null_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∃ Z : Set α, μ Z = 0 ∧ ∀ x, x ∉ Z → P x :=
  ⟨{x | ¬P x}, ae_iff.mp h, fun _ hx => not_not.mp hx⟩

/-- The official target from the weakest forms of the three dynamical parts. -/
theorem main_of_weak_parts (h1 : Persistence) (h2 : InteriorConvergenceWeak)
    (h3 : SaddleAvoidanceSpan) :
    type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main :=
  main_of_parts h1 (interiorConvergence_of_weak h2) (saddleAvoidance_of_span h3)

#print axioms eigenvalue_gt_of_mem_topSpace
#print axioms gap_of_span_eq_topSpace
#print axioms gap_iff_span_eq_topSpace
#print axioms posDef_limit_of_floor
#print axioms interiorConvergence_of_weak
#print axioms saddleAvoidance_of_span
#print axioms exists_null_of_ae
#print axioms main_of_weak_parts

end ClaudeHebbianBridges
