import HebbianLyapunovForm
import HebbianQuadraticTrapping
import HebbianTranslateNull

/-! A positive real eigenvalue in finite dimensions gives a Haar-null forward
trapped set near any strictly differentiable point of the vector field. -/

namespace HebbianUnstableNull

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem trapped_ball_null (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    {F : E → E} {L : E →L[ℝ] E} {p : E} (hd : HasStrictFDerivAt F L p)
    (e : E) (he : e ≠ 0) {γ : ℝ} (hγ : 0 < γ) (hLe : L e = γ • e) :
    ∃ R > 0, μ (HebbianQuadraticTrapping.trapped F (Metric.ball p R)) = 0 := by
  obtain ⟨r,c,B,hr,hc,hBe,hB⟩ := HebbianLyapunovForm.exists_certificate L e hγ he hLe
  obtain ⟨R,hR,hdiff⟩ := HebbianQuadraticTrapping.local_pair_nonpos B hd hr hc hB
  refine ⟨R,hR,HebbianTranslateNull.null_of_pairwise_nonpos μ (fun x => B x x)
    (B.continuous.clm_apply continuous_id) e ?_ hdiff⟩
  intro t ht
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [mul_pos (sq_pos_of_ne_zero ht) hBe]

#print axioms trapped_ball_null

end HebbianUnstableNull
