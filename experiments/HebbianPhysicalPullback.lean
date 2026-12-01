import OMAStatements.S_aist_hebbian_antihebbian_global_stability

namespace HebbianPhysicalPullback

open Matrix Set MeasureTheory TopologicalSpace OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology NNReal

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem reverse_dist {F : E → E} {S : Set E} {K : ℝ≥0} (hF : LipschitzOnWith K F S)
    {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → E}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (F (f t)) (Ici 0) t)
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (F (g t)) (Ici 0) t)
    (hfs : MapsTo f (Icc 0 T) S) (hgs : MapsTo g (Icc 0 T) S) :
    dist (f 0) (g 0) ≤ Real.exp (K*T)*dist (f T) (g T) := by
  let r (u : ℝ) := T-u
  have hr : MapsTo r (Icc 0 T) (Icc 0 T) := fun u hu => ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have hrc : Continuous r := continuous_const.sub continuous_id
  have hc {p : ℝ → E} (hp : ∀ t ≥ 0, HasDerivWithinAt p (F (p t)) (Ici 0) t) :
      ContinuousOn (p ∘ r) (Icc 0 T) := by
    have hh : ContinuousOn p (Ici 0) := fun x hx => (hp x hx).continuousWithinAt
    exact hh.comp hrc.continuousOn fun u hu => (hr hu).1
  have hd {p : ℝ → E} (hp : ∀ t ≥ 0, HasDerivWithinAt p (F (p t)) (Ici 0) t)
      (u : ℝ) (hu : u ∈ Ico 0 T) : HasDerivWithinAt (p ∘ r) (-F (p (r u))) (Ici u) u := by
    have hpos : 0 < r u := sub_pos.mpr hu.2
    have hr' : HasDerivAt r (-1) u := (hasDerivAt_id u).const_sub T
    have hh := (hp (r u) hpos.le).hasDerivAt (Ici_mem_nhds hpos)
    simpa only [neg_one_smul] using (hh.scomp u hr').hasDerivWithinAt (s := Ici u)
  have hh := dist_le_of_trajectories_ODE_of_mem (s := fun _ => S) (v := fun _ x => -F x)
    (fun _ _ => hF.neg) (hc hf) (hd hf) (fun u hu => hfs (hr (Ico_subset_Icc_self hu)))
    (hc hg) (hd hg) (fun u hu => hgs (hr (Ico_subset_Icc_self hu))) le_rfl T ⟨hT,le_rfl⟩
  simpa only [Function.comp_apply,r,sub_self,sub_zero,mul_comm] using hh

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem null_lipschitz_image (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {S : Set E} (hS : μ S = 0) {f : E → E} {K : ℝ≥0} (hf : LipschitzOnWith K f S) :
    μ (f '' S) = 0 := by
  let H := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) (X := E)
  have hH : H S = 0 := (Measure.absolutelyContinuous_isAddHaarMeasure H μ) hS
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ H
  exact le_antisymm ((hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (by positivity)).trans
    (by change _ * H S ≤ 0; rw [hH,mul_zero])) bot_le

/-- Pullback of an outer-null terminal set along every solution staying in one
Lipschitz region for a fixed time. A preconstructed everywhere-defined flow is unnecessary. -/
theorem null_predecessors_on (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {S Z : Set E} (hZ : μ Z = 0) {F : E → E} {K : ℝ≥0} (hF : LipschitzOnWith K F S)
    {T : ℝ} (hT : 0 ≤ T) :
    μ {x | ∃ f : ℝ → E, f 0 = x ∧ f T ∈ Z ∧ MapsTo f (Icc 0 T) S ∧
      ∀ t ≥ 0, HasDerivWithinAt f (F (f t)) (Ici 0) t} = 0 := by
  classical
  let P (y : E) (f : ℝ → E) := f T = y ∧ MapsTo f (Icc 0 T) S ∧
    ∀ t ≥ 0, HasDerivWithinAt f (F (f t)) (Ici 0) t
  let D : Set E := {y | y ∈ Z ∧ ∃ f, P y f}
  let p (y : E) : ℝ → E := if h : ∃ f, P y f then h.choose else 0
  have hp {y : E} (hy : y ∈ D) : P y (p y) := by
    dsimp only [p]
    rw [dif_pos hy.2]
    exact hy.2.choose_spec
  let back (y : E) := p y 0
  let L : ℝ≥0 := ⟨Real.exp (K*T),(Real.exp_pos _).le⟩
  have hlip : LipschitzOnWith L back D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have H := reverse_dist hF hT (hp hy).2.2 (hp hz).2.2 (hp hy).2.1 (hp hz).2.1
    change dist (p y 0) (p z 0) ≤ Real.exp (K*T)*dist y z
    simpa only [(hp hy).1,(hp hz).1] using H
  apply measure_mono_null _ (null_lipschitz_image μ (measure_mono_null (fun y h => h.1 : D ⊆ Z) hZ) hlip)
  rintro x ⟨f,hx,hz,hs,hd⟩
  have hy : f T ∈ D := ⟨hz,f,rfl,hs,hd⟩
  refine ⟨f T,hy,?_⟩
  have H := reverse_dist hF hT (hp hy).2.2 hd (hp hy).2.1 hs
  rw [(hp hy).1,dist_self,mul_zero,dist_le_zero] at H
  exact H.trans hx

end Geometry

abbrev State (k n : ℕ) := (Fin k → Fin n → ℝ) × (UT k → ℝ)

def upper {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (ij : UT k) : ℝ := Y ij.1.1 ij.1.2

def state {k n : ℕ} (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ) (t : ℝ) : State k n :=
  (W t,upper (Matrix.of (M t)))

noncomputable def field {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : State k n) : State k n :=
  (Matrix.of.symm (rhsW A (Matrix.of x.1) (symOf x.2)), upper (rhsM τ A (Matrix.of x.1) (symOf x.2)))

private theorem sym_of_upper {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℝ} (h : Y.IsHermitian) :
    symOf (upper Y) = Y := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf,upper,hij]
  · simpa [symOf,upper,hij] using congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

private theorem packed_deriv {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (state W M) (field τ A (state W M t)) (Ici 0) t := by
  obtain ⟨hp,hw,hm⟩ := sol t ht
  unfold field state
  simp only [sym_of_upper hp.isHermitian]
  apply hw.prodMk
  apply hasDerivWithinAt_pi.mpr
  intro ij
  exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hm ij.1.1) ij.1.2

open scoped Matrix.Norms.Elementwise

private theorem smooth_sym {k n : ℕ} : ContDiff ℝ 1 (fun x : State k n => symOf x.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  by_cases h : i ≤ j <;> simp only [symOf,of_apply,h,reduceDIte] <;> fun_prop

private theorem smooth_det_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {D : E → Matrix (Fin k) (Fin k) ℝ} {x : E}
    (hd : ∀ i j, ContDiffAt ℝ 1 (fun y => D y i j) x) : ContDiffAt ℝ 1 (fun y => (D y).det) x := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem smooth_inverse {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (h : IsUnit Y) :
    ContDiffAt ℝ 1 (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹) Y := by
  have hdet : ContDiffAt ℝ 1 (fun B : Matrix (Fin k) (Fin k) ℝ => B.det) Y :=
    smooth_det_entries (fun i j => by fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply ContDiffAt.mul (hdet.inv (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)))
  apply smooth_det_entries
  intro u v
  by_cases huv : u=j <;> simp only [Matrix.updateRow_apply,huv,reduceIte] <;> fun_prop

private theorem smooth_mul_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {F : E → Matrix (Fin a) (Fin b) ℝ} {G : E → Matrix (Fin b) (Fin c) ℝ} {x : E}
    (hf : ∀ i j, ContDiffAt ℝ 1 (fun y => F y i j) x)
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) x) (i : Fin a) (j : Fin c) :
    ContDiffAt ℝ 1 (fun y => (F y*G y) i j) x := by
  simp only [Matrix.mul_apply]
  fun_prop

private theorem smooth_field {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {x : State k n}
    (hx : (symOf x.2).det ≠ 0) : ContDiffAt ℝ 1 (field τ A) x := by
  have hi := (smooth_inverse (symOf x.2) ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hx))).comp x (smooth_sym (n := n)).contDiffAt
  have hinv : ContDiffAt ℝ 1 (fun y : State k n => (symOf y.2)⁻¹) x := hi
  have hm := (smooth_sym (k := k) (n := n)).contDiffAt (x := x)
  have hij (i j : Fin k) := contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j
  have hmij (i j : Fin k) := contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j
  have hw (i : Fin k) (j : Fin n) : ContDiffAt ℝ 1 (fun y : State k n => Matrix.of y.1 i j) x := by
    change ContDiffAt ℝ 1 (fun y : State k n => y.1 i j) x
    fun_prop
  have hwT (i : Fin n) (j : Fin k) : ContDiffAt ℝ 1 (fun y : State k n => (Matrix.of y.1)ᵀ i j) x := hw j i
  have ha (i j : Fin n) : ContDiffAt ℝ 1 (fun _ : State k n => A i j) x := contDiffAt_const
  have hwa := smooth_mul_entries (smooth_mul_entries hij hw) ha
  have hdrive := smooth_mul_entries (smooth_mul_entries hwa hwT) hij
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    exact contDiffAt_const.mul ((hwa i j).sub (hw i j))
  · apply contDiffAt_pi.mpr
    intro ij
    exact contDiffAt_const.mul ((hdrive ij.1.1 ij.1.2).sub (hmij ij.1.1 ij.1.2))

private def block (k n j : ℕ) : Set (State k n) := Metric.closedBall 0 j ∩
  {x | 1 ≤ ((j:ℝ)+1)*|(symOf x.2).det|}

private theorem block_compact {k n j : ℕ} : IsCompact (block k n j) := by
  have hc : Continuous (fun x : State k n => (symOf x.2).det) :=
    continuous_id.matrix_det.comp (smooth_sym (n := n)).continuous
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_const.mul hc.abs))

private theorem block_lipschitz {k n j : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L, LipschitzOnWith L (field (k := k) τ A) (block k n j) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact block_compact
  intro x hx
  have hn : (symOf x.2).det ≠ 0 := by
    intro he
    have hh := hx.2
    norm_num [he] at hh
  obtain ⟨L,V,hV,hlip⟩ := (smooth_field τ A hn).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hlip⟩

private theorem path_in_block {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {T : ℝ} (_hT : 0 ≤ T) : ∃ j : ℕ, MapsTo (state W M) (Icc 0 T) (block k n j) := by
  let f := state W M
  have hf : ContinuousOn f (Icc 0 T) := fun t ht =>
    (packed_deriv sol ht.1).continuousWithinAt.mono (fun _ hu => hu.1)
  let d (t : ℝ) := |(symOf (f t).2).det|
  have hc : Continuous (fun x : State k n => (symOf x.2).det) :=
    continuous_id.matrix_det.comp (smooth_sym (n := n)).continuous
  have hd : ContinuousOn d (Icc 0 T) := hc.abs.comp_continuousOn hf
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < d t := by
    dsimp only [d,f,state]
    rw [sym_of_upper (sol t ht.1).1.isHermitian,abs_pos]
    exact (sol t ht.1).1.det_pos.ne'
  have hb := hf.norm.add (hd.inv₀ fun u hu => (hp u hu).ne')
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image hb
  obtain ⟨j,hj⟩ := exists_nat_ge R
  refine ⟨j,?_⟩
  intro t ht
  have hbound : ‖f t‖+(d t)⁻¹ ≤ (j:ℝ) := (hR ⟨t,ht,rfl⟩).trans hj
  refine ⟨?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    linarith [inv_pos.mpr (hp t ht)]
  · change 1 ≤ ((j:ℝ)+1)*d t
    have hle : (d t)⁻¹ ≤ (j:ℝ)+1 := by linarith [norm_nonneg (f t)]
    simpa only [inv_mul_cancel₀ (hp t ht).ne'] using mul_le_mul_of_nonneg_right hle (hp t ht).le

/-- Product volume on the official initial coordinates is additive Haar measure. -/
theorem official_volume_haar {k n : ℕ} : Measure.IsAddHaarMeasure (volume : Measure (State k n)) := by
  have htr : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) := isAddHaarMeasure_volume_pi (Fin n)
  have hut : Measure.IsAddHaarMeasure (volume : Measure (UT k → ℝ)) := isAddHaarMeasure_volume_pi (UT k)
  have hw : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin k => (volume : Measure (Fin n → ℝ)))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) (volume : Measure (UT k → ℝ))

/-- In the official upper-triangular Lebesgue coordinates, the set of all initial
states admitting a global solution hitting a prescribed null set at T is null. -/
theorem physical_null_pullback {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {Z : Set (State k n)} (hZ : volume Z = 0) {T : ℝ} (hT : 0 ≤ T) :
    volume {x : State k n | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
      IsSolution τ A W M ∧ W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧ state W M T ∈ Z} = 0 := by
  let H (j : ℕ) : Set (State k n) := {x | ∃ f : ℝ → State k n, f 0 = x ∧ f T ∈ Z ∧
    MapsTo f (Icc 0 T) (block k n j) ∧ ∀ t ≥ 0, HasDerivWithinAt f (field τ A (f t)) (Ici 0) t}
  have hV := official_volume_haar (k := k) (n := n)
  have hnull (j : ℕ) : volume (H j) = 0 := by
    obtain ⟨L,hL⟩ := block_lipschitz (j := j) (k := k) τ A
    exact null_predecessors_on volume hZ hL hT
  apply measure_mono_null _ (measure_iUnion_null hnull)
  rintro x ⟨W,M,sol,hW,hM,hZt⟩
  obtain ⟨j,hj⟩ := path_in_block sol hT
  refine mem_iUnion.mpr ⟨j,state W M,?_,hZt,hj,fun _ ht => packed_deriv sol ht⟩
  apply Prod.ext hW
  funext ij
  change upper (Matrix.of (M 0)) ij = _
  rw [hM]
  simp [upper,symOf,ij.2]

/-- One official null set simultaneously excludes visits at all specified countably
many times, for every global solution with those initial data. -/
theorem countable_terminal_exclusion {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Z : ℕ → Set (State k n)) (hZ : ∀ j, volume (Z j) = 0)
    (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) :
    ∃ B : Set (State k n), volume B = 0 ∧ ∀ x ∉ B,
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → Matrix.of (M 0) = symOf x.2 →
        ∀ j, state W M (T j) ∉ Z j := by
  let Bad (j : ℕ) : Set (State k n) := {x | ∃ W M, IsSolution τ A W M ∧
    W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧ state W M (T j) ∈ Z j}
  refine ⟨⋃ j, Bad j,measure_iUnion_null (fun j => physical_null_pullback τ A (hZ j) (hT j)),?_⟩
  intro x hx W M sol hW hM j hj
  exact hx (mem_iUnion.mpr ⟨j,W,M,sol,hW,hM,hj⟩)

/-- Physical paths whose entire future stays in a given part of the official state space. -/
def trappedStates {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (State k n)) : Set (State k n) :=
  {x | ∃ f : ℝ → State k n, f 0 = x ∧ ∀ t ≥ 0,
    f t ∈ S ∧ HasDerivWithinAt f (field τ A (f t)) (Ici 0) t}

/-- An arbitrary family of possible limits, each with a neighborhood having a null
forward-trapped set, is avoided by every convergent solution outside a single null set. -/
theorem null_local_traps_exclude_limits {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (P : Set (State k n)) (hP : ∀ p ∈ P, ∃ S : Set (State k n), IsOpen S ∧ p ∈ S ∧
      volume (trappedStates τ A S) = 0) :
    ∃ Z : Set (State k n), volume Z = 0 ∧ ∀ x ∉ Z,
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → Matrix.of (M 0) = symOf x.2 →
        ∀ p ∈ P, ¬ Filter.Tendsto (state W M) Filter.atTop (𝓝 p) := by
  let G := {S ∈ countableBasis (State k n) | volume (trappedStates τ A S) = 0}
  let N := ⋃ S ∈ G, trappedStates τ A S
  have hc : G.Countable := (countable_countableBasis _).mono fun _ h => h.1
  have hN : volume N = 0 := (measure_biUnion_null_iff hc).mpr fun _ h => h.2
  obtain ⟨Z,hZ,havoid⟩ := countable_terminal_exclusion τ A (fun _ => N) (fun _ => hN)
    (fun j => (j:ℝ)) (fun j => Nat.cast_nonneg j)
  refine ⟨Z,hZ,?_⟩
  intro x hx W M sol hW hM p hp hlim
  obtain ⟨S,hopen,hpS,hnull⟩ := hP p hp
  obtain ⟨U,hU,hpU,hUS⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hpS hopen
  have hUG : U ∈ G := by
    refine ⟨hU,measure_mono_null ?_ hnull⟩
    rintro q ⟨f,h0,hf⟩
    exact ⟨f,h0,fun t ht => ⟨hUS (hf t ht).1,(hf t ht).2⟩⟩
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (hlim (((isBasis_countableBasis _).isOpen hU).mem_nhds hpU))
  obtain ⟨j,hj⟩ := exists_nat_ge R
  apply havoid x hx W M sol hW hM j
  apply mem_biUnion hUG
  refine ⟨fun t => state W M ((j:ℝ)+t),by simp,?_⟩
  intro t ht
  have htn : 0 ≤ (j:ℝ)+t := add_nonneg (Nat.cast_nonneg _) ht
  have hd : HasDerivWithinAt (fun s : ℝ => (j:ℝ)+s) 1 (Ici 0) t := (hasDerivWithinAt_id _ _).const_add _
  have hmap : MapsTo (fun s : ℝ => (j:ℝ)+s) (Ici 0) (Ici 0) := fun u hu => show (0:ℝ) ≤ (j:ℝ)+u from add_nonneg (Nat.cast_nonneg j) hu
  exact ⟨hR _ (by linarith),by simpa only [Function.comp_def,one_smul] using (packed_deriv sol htn).scomp t hd hmap⟩

end HebbianPhysicalPullback
