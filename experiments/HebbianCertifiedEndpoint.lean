import HebbianEndpointPatchNull
import HebbianEndpointLayers
import HebbianCertifiedSaddles

/-! All-dimensional endpoint persistence and principal single-point convergence
in the independent physical initialization coordinates. -/
namespace HebbianCertifiedEndpoint

open Matrix Set Filter MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State)
open HebbianEndpointFiniteGain (feedback defect)
open HebbianEndpointLayers (layer radius)
open HebbianEndpointPatchNull (BadOriginal)
open scoped Topology NNReal

/-- Positive input feedback gives a uniform input Rayleigh floor. -/
private theorem input_floor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ (A-ℓ • 1).PosSemidef := by
  obtain ⟨ℓ,hℓ,hq⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  refine ⟨ℓ,hℓ,Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _))) ?_⟩
  intro v
  simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using hq v

/-- One exceptional set works simultaneously for every official solution of
the endpoint system. No eigengap is required for this persistence assertion. -/
theorem endpoint_persistence {k n : ℕ} (hkn : k < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ Z : Set (State k n), volume Z = 0 ∧
      ∀ W₀ u, (W₀,u) ∉ Z → (symOf u).PosDef →
        ∀ W M, IsSolution (1/2) A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
          ClaudeHebbianEndgame.HasFloor M := by
  classical
  obtain ⟨ℓ,hℓ,hAlo⟩ := input_floor hA
  let Z := ⋃ m : ℕ, BadOriginal A (layer k n m)
  have hm (m : ℕ) : volume (BadOriginal A (layer k n m)) = 0 := by
    by_cases he : (layer k n m).Nonempty
    · let r : ℝ≥0 := ⟨radius m,(HebbianEndpointLayers.radius_pos m).le⟩
      have hs := fun x (hx : x ∈ layer k n m) => HebbianEndpointLayers.mem_layer_bounds hx
      exact HebbianEndpointPatchNull.bad_original_null hA.posSemidef hℓ hAlo hkn
        he (HebbianEndpointLayers.layer_measurable m) r (HebbianEndpointLayers.floor_pos m)
        (HebbianEndpointLayers.radius_pos m).le (HebbianEndpointLayers.floor_pos m)
        (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).1)
        (fun x hx => (hs x hx).2.2.1) (fun x hx => (hs x hx).2.2.2.2.2.1)
        (fun x hx => by simpa only [add_comm (defect x)] using (hs x hx).2.2.2.2.2.2)
        (fun x hx => (hs x hx).2.2.2.1) (fun x hx => (hs x hx).2.2.2.2.1)
    · have hem : layer k n m = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      simp [BadOriginal,hem]
  refine ⟨Z,measure_iUnion_null hm,?_⟩
  intro W₀ u hz hp W M sol hw hM
  by_contra hf
  have hin : (W₀,u) ∈ ⋃ m : ℕ, layer k n m := by
    rw [HebbianEndpointLayers.iUnion_layer]
    exact hp
  obtain ⟨m,hm⟩ := mem_iUnion.mp hin
  exact hz (mem_iUnion.mpr ⟨m,hm,W,M,sol,hw,hM,hf⟩)

/-- The conclusion of the original target for every allowed n,k,A,c at the endpoint. -/
theorem official_endpoint {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (c : ℝ)
    (hc : Module.finrank ℝ (topSpace A c) = k) :
    ∃ Z : Set (State k n), volume Z = 0 ∧
      ∀ W₀ u, (W₀,u) ∉ Z → (symOf u).PosDef →
      ∀ W M, IsSolution (1/2) A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst Mst, Tendsto (fun t => (W t,M t)) atTop (𝓝 (Wst,Mst)) ∧
          (Matrix.of Mst).PosDef ∧ rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM (1/2) A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) = topSpace A c := by
  have ht : (0:ℝ)<1/2 := by norm_num
  obtain ⟨Z,hZ,hp⟩ := endpoint_persistence hkn hA
  obtain ⟨Y,hY,hs⟩ := HebbianCertifiedSaddles.saddle_avoidance n k hk hkn A hA c hc _ ht le_rfl
  refine ⟨Z∪Y,measure_union_null hZ hY,?_⟩
  intro W₀ u hx hu W M sol hw hM
  have hf := hp W₀ u (fun hz => hx (Or.inl hz)) hu W M sol hw hM
  obtain ⟨Wst,Mst,hlim,hpos⟩ := HebbianCertifiedInterior.interior_convergence n k hk hkn
    A hA c hc _ ht le_rfl W M sol hf
  have hg := hs W₀ u (fun hy => hx (Or.inr hy)) hu W M sol hw hM Wst Mst hlim hpos
  exact ⟨Wst,Mst,hlim,hpos,ClaudeHebbianEndgame.endgame ht hA.isHermitian hc sol hlim hpos hg⟩

end HebbianCertifiedEndpoint
