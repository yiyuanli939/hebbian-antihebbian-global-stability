import HebbianPhysicalEnergyGap
import HebbianCompactDissipation
import HebbianFiniteEnergyLevels
import HebbianAsymptoticRest

/-! Point convergence on an interior compact tail in the time and state
coordinates of the official problem. -/
namespace HebbianCompactPointLimit

open Matrix Filter Set OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius Topology

variable {k n : ℕ}

noncomputable def coordinate : HebbianPhysicalPath.State k n ≃L[ℝ] HebbianEnergyTaylor.State k n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (Matrix.of x.1,Matrix.of x.2)
    invFun := fun x => (Matrix.of.symm x.1,Matrix.of.symm x.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem box_bound {K : Set (HebbianPhysicalPath.State k n)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, (Matrix.of x.2).PosDef) :
    ∃ B>0, ∀ x ∈ K, ‖Matrix.of x.2‖ ≤ B ∧ ‖(Matrix.of x.2)⁻¹‖ ≤ B ∧ ‖Matrix.of x.1‖ ≤ B := by
  let f := fun x : HebbianPhysicalPath.State k n =>
    max ‖(coordinate x).2‖ (max ‖(coordinate x).2⁻¹‖ ‖(coordinate x).1‖)
  have hcont : ContinuousOn f K := by
    intro x hx
    have hM := (coordinate (k:=k) (n:=n)).continuous.snd.continuousAt (x:=x)
    have hi : ContinuousAt (fun y : Matrix (Fin k) (Fin k) ℝ => y⁻¹) ((coordinate x).2) :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hpos x hx).det_pos.ne')
    have hinv : ContinuousAt (fun y : HebbianPhysicalPath.State k n => ((coordinate y).2)⁻¹) x :=
      hi.comp (f:=fun y : HebbianPhysicalPath.State k n => (coordinate y).2) hM
    have hw : ContinuousAt (fun y : HebbianPhysicalPath.State k n => (coordinate y).1) x :=
      coordinate.continuous.fst.continuousAt
    have hF : ContinuousAt f x := hM.norm.sup (hinv.norm.sup hw.norm)
    exact hF.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hcont
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro x hx
  have h := (hB (Set.mem_image_of_mem f hx)).trans (le_max_right 1 B)
  exact ⟨(le_max_left _ _).trans h,((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

/-- Uniform quadratic dissipation of the specified physical energy on a
compact interior tail implies convergence to a single positive equilibrium.
The finite energy levels and their quadratic approximation are conclusions
of the physical matrix equations. -/
theorem of_strong_dissipation (hk : 0<k) (hn : 0<n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {τ a c : ℝ} (hτ : 0<τ) (hhalf : τ ≤ 1/2) (hc : 0<c)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {K : Set (HebbianPhysicalPath.State k n)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, (Matrix.of x.2).PosDef) (hstay : ∀ᶠ t in atTop,(W t,M t)∈K)
    (hdiss : ∀ᶠ t in atTop, ∃ d, HasDerivAt (fun u => HebbianEnergyTaylor.energy a A (coordinate (W u,M u))) d t ∧
      c*‖coordinate (HebbianPhysicalPath.field τ A (W t,M t))‖^2 ≤ d) :
    ∃ p : HebbianPhysicalPath.State k n, Tendsto (fun t => (W t,M t)) atTop (𝓝 p) ∧
      (Matrix.of p.2).PosDef ∧ rhsW A (Matrix.of p.1) (Matrix.of p.2)=0 ∧
      rhsM τ A (Matrix.of p.1) (Matrix.of p.2)=0 := by
  let z := fun t => coordinate (W t,M t)
  let v := fun t => coordinate (HebbianPhysicalPath.field τ A (W t,M t))
  let V := fun t => HebbianEnergyTaylor.energy a A (z t)
  obtain ⟨B,hB,hbox⟩ := box_bound hK hpos
  obtain ⟨ε,hε,L,hL,happrox⟩ :=
    HebbianPhysicalEnergyGap.approximation_by_levels (k:=k) a A hA τ hτ.ne' B hB
  have hv : Tendsto v atTop (𝓝 0) := by
    have hh := coordinate.continuous.continuousAt.tendsto.comp
      (HebbianAsymptoticRest.field_tendsto_zero hk hn hτ hhalf hA sol hK hpos hstay)
    simpa only [v,Function.comp_def,map_zero] using hh
  have hv0 : ∀ᶠ t in atTop, ‖v t‖<ε := hv.norm.eventually_lt_const (by simpa using hε)
  have hnear : ∀ᶠ t in atTop, ∃ q ∈ HebbianQuarticLevels.levels k hA, |V t-q| ≤ (L*‖v t‖)^2 := by
    filter_upwards [hstay,hv0] with t ht hnorm
    obtain ⟨hm,hi,hw⟩ := hbox (W t,M t) ht
    exact happrox _ _ (hpos _ ht) hm hi hw hnorm
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hdiss.and hstay).and (eventually_gt_atTop (0:ℝ)))
  have hd (t : ℝ) (ht : T ≤ t) : HasDerivAt V (deriv V t) t ∧ c*‖v t‖^2 ≤ deriv V t := by
    obtain ⟨d,hh,hs⟩ := (hT t ht).1.1
    change HasDerivAt V d t at hh
    rw [hh.deriv]
    exact ⟨hh,hs⟩
  have hz (t : ℝ) (ht : T ≤ t) : HasDerivAt z (v t) t := by
    have hs := sol t (hT t ht).2.le
    exact coordinate.hasFDerivAt.comp_hasDerivAt t
      ((hs.2.1.prodMk hs.2.2).hasDerivAt (Ici_mem_nhds (hT t ht).2))
  have hmono : MonotoneOn V (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).1.hasDerivWithinAt)
    intro u hu
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hd u (interior_subset hu)).2
  let g := fun t => V (max T t)
  have hmg : Monotone g := by
    intro i j hij
    exact hmono (show max T i ∈ Ici T from le_max_left T i)
      (show max T j ∈ Ici T from le_max_left T j) (max_le_max_left T hij)
  have hbdd : BddAbove (range g) := by
    obtain ⟨D,hD⟩ := hK.bddAbove_image ((HebbianEnergyTaylor.smooth_energy (k:=k) a A).continuous.comp coordinate.continuous).continuousOn
    refine ⟨D,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hD (Set.mem_image_of_mem _ (hT (max T t) (le_max_left ..)).1.2)
  let h := ⨆ t, g t
  have hclamp : g =ᶠ[atTop] V := by
    filter_upwards [eventually_ge_atTop T] with t ht using congrArg V (max_eq_right ht)
  have hlim : Tendsto V atTop (𝓝 h) := (tendsto_atTop_ciSup hmg hbdd).congr' hclamp
  have hle : ∀ᶠ t in atTop,V t ≤ h := by
    filter_upwards [hclamp] with t ht using ht ▸ (le_ciSup hbdd t)
  obtain ⟨p,hp⟩ := HebbianFiniteEnergyLevels.point_of_quadratic_rounding hL hc hz
    (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2) hv hlim hle
    (HebbianQuarticLevels.levels k hA) hnear
  have hr : Tendsto (fun t => (W t,M t)) atTop (𝓝 (coordinate.symm p)) :=
    coordinate.symm.continuous.continuousAt.tendsto.comp hp
  obtain ⟨hpd,hw,hm⟩ := HebbianInteriorConclusion.cluster_equilibrium hk hn hτ hhalf hA sol hK hpos hstay hr.mapClusterPt
  exact ⟨coordinate.symm p,hr,hpd,hw,hm⟩

/-- All allowed dimensions and all positive-definite covariances: compact
containment in the positive-feedback domain alone forces a single point
limit satisfying both original equilibrium equations. -/
theorem compact_interior_point_limit (hk : 0<k) (hn : 0<n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {τ : ℝ} (hτ : 0<τ) (hhalf : τ ≤ 1/2)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {K : Set (HebbianPhysicalPath.State k n)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, (Matrix.of x.2).PosDef) (hstay : ∀ᶠ t in atTop,(W t,M t)∈K) :
    ∃ p : HebbianPhysicalPath.State k n, Tendsto (fun t => (W t,M t)) atTop (𝓝 p) ∧
      (Matrix.of p.2).PosDef ∧ rhsW A (Matrix.of p.1) (Matrix.of p.2)=0 ∧
      rhsM τ A (Matrix.of p.1) (Matrix.of p.2)=0 := by
  let f := fun z : HebbianPhysicalPath.State k n => (coordinate z).2
  have hs : IsCompact (f '' K) := hK.image coordinate.continuous.snd
  have hpd : ∀ M ∈ f '' K, M.PosDef := by rintro _ ⟨x,hx,rfl⟩; exact hpos x hx
  obtain ⟨a,_,c,hc,hd⟩ := HebbianCompactDissipation.strong_dissipation_state hA hτ hhalf hs hpd
  apply of_strong_dissipation (a:=a) hk hn hA hτ hhalf hc sol hK hpos hstay
  filter_upwards [hstay,eventually_gt_atTop (0:ℝ)] with t ht ht'
  exact hd sol ht' (Set.mem_image_of_mem f ht)

#print axioms compact_interior_point_limit
#print axioms of_strong_dissipation

end HebbianCompactPointLimit
