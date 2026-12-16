import SurfaceHolderJets
import HolderResidualPolynomials

noncomputable section

open Filter Function Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

variable {ι E M : Type*} [MetricSpace E]

/-- The finite product norm is the maximum of the bounded chart Hölder norms. -/
abbrev ChartHolder (α : ℝ≥0) (K : ι → Set E) :=
  (i : ι) → HolderSpace α (K i) ℝ

/-- Pointwise chart readings are bounded linear functionals. -/
def chartHolderEval (α : ℝ≥0) (K : ι → Set E) (i : ι) (x : K i) :
    ChartHolder α K →L[ℝ] ℝ :=
  (HolderSpace.evalCLM x).comp (ContinuousLinearMap.proj i)

@[simp] theorem chartHolderEval_apply (α : ℝ≥0) (K : ι → Set E) (i : ι)
    (x : K i) (J : ChartHolder α K) : chartHolderEval α K i x J = J i x := rfl

/-- Closed linear compatibility means equal point values at every pair of
coordinate representatives of a single point. -/
def compatibleChartHolder (α : ℝ≥0) (K : ι → Set E)
    (loc : (i : ι) → K i → M) : Submodule ℝ (ChartHolder α K) :=
  ⨅ (i : ι) (j : ι) (x : K i) (y : K j) (_ : loc i x = loc j y),
    (chartHolderEval α K i x - chartHolderEval α K j y).ker

theorem mem_compatibleChartHolder_iff {α : ℝ≥0} {K : ι → Set E}
    {loc : (i : ι) → K i → M} {J : ChartHolder α K} :
    J ∈ compatibleChartHolder α K loc ↔
      ∀ i j x y, loc i x = loc j y → J i x = J j y := by
  simp [compatibleChartHolder, sub_eq_zero]

theorem isClosed_compatibleChartHolder (α : ℝ≥0) (K : ι → Set E)
    (loc : (i : ι) → K i → M) :
    IsClosed (compatibleChartHolder α K loc : Set (ChartHolder α K)) := by
  change IsClosed {J | J ∈ compatibleChartHolder α K loc}
  simp only [mem_compatibleChartHolder_iff, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (chartHolderEval α K i x).continuous (chartHolderEval α K j y).continuous

instance completeSpace_compatibleChartHolder [Fintype ι] (α : ℝ≥0) (K : ι → Set E)
    (loc : (i : ι) → K i → M) : CompleteSpace (compatibleChartHolder α K loc) :=
  (isClosed_compatibleChartHolder α K loc).completeSpace_coe

/-- A covering family of compatible chart readings determines one function. -/
theorem existsUnique_globalChartHolderValue {α : ℝ≥0} {K : ι → Set E}
    {loc : (i : ι) → K i → M} (J : compatibleChartHolder α K loc)
    (hcover : ∀ z : M, ∃ i x, loc i x = z) :
    ∃! u : M → ℝ, ∀ i x, u (loc i x) = J.val i x := by
  classical
  have hpre (z : M) : ∃ p : Σ i, K i, loc p.1 p.2 = z := by
    obtain ⟨i, x, h⟩ := hcover z
    exact ⟨⟨i, x⟩, h⟩
  let point (z : M) := (hpre z).choose
  have hpoint (z : M) : loc (point z).1 (point z).2 = z := (hpre z).choose_spec
  let u (z : M) := J.val (point z).1 (point z).2
  have hj := mem_compatibleChartHolder_iff.mp J.property
  refine ⟨u, fun i x => hj _ _ _ _ (hpoint (loc i x)), ?_⟩
  intro v hv
  funext z
  exact (congrArg v (hpoint z)).symm.trans (hv _ _)

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.isClosed_compatibleChartHolder
#print axioms PLaplaceGenus.DirichletHolder.completeSpace_compatibleChartHolder
#print axioms PLaplaceGenus.DirichletHolder.existsUnique_globalChartHolderValue

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
open scoped BoundedContinuousFunction

variable {M ι : Type*} [TopologicalSpace M] (c : ι → RelativelyCompactSurfaceChart M)

private abbrev K (i : ι) := (c i).coordinateClosure
private def loc (i : ι) (x : K c i) : M := (c i).coordinates.symm x

/-- Scalar Hölder functions on the surface represented in a finite atlas.
The norm is inherited from the product of the closed-chart Hölder spaces. -/
abbrev SurfaceHolder (α : ℝ≥0) :=
  compatibleChartHolder α (K c) (loc c)

private theorem core_cover (hcover : (⋃ i, (c i).innerSource) = univ) (z : M) :
    ∃ i, z ∈ (c i).source := by
  have hz : z ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ z
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact ⟨i, (c i).innerSource_subset_source hi⟩

private theorem map_core (i : ι) :
    MapsTo (c i).coordinates (c i).source (K c i) :=
  fun x hx => ⟨x, subset_closure hx, rfl⟩

private theorem coordinates_left_inv_on_source (i : ι) :
    LeftInvOn (c i).coordinates.symm (c i).coordinates (c i).source := by
  intro x hx
  exact (c i).coordinates.left_inv (by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hx)

private theorem core_point_cover (hcover : (⋃ i, (c i).innerSource) = univ) (z : M) :
    ∃ i q, loc c i q = z := by
  obtain ⟨i, hi⟩ := core_cover c hcover z
  exact ⟨i, ⟨_, map_core c i hi⟩, coordinates_left_inv_on_source c i hi⟩

/-- Read the scalar function represented by a compatible collection of chart values. -/
def surfaceHolderValue (hcover : (⋃ i, (c i).innerSource) = univ) {α : ℝ≥0}
    (J : SurfaceHolder c α) : M → ℝ :=
  (existsUnique_globalChartHolderValue J (core_point_cover c hcover)).choose

@[simp] theorem surfaceHolderValue_apply_coordinates
    (hcover : (⋃ i, (c i).innerSource) = univ) {α : ℝ≥0} (J : SurfaceHolder c α)
    (i : ι) (q : (c i).coordinateClosure) :
    surfaceHolderValue c hcover J ((c i).coordinates.symm q) = J.val i q :=
  (existsUnique_globalChartHolderValue J (core_point_cover c hcover)).choose_spec.1 i q

theorem continuous_surfaceHolderValue
    (hcover : (⋃ i, (c i).innerSource) = univ) {α : ℝ≥0} (J : SurfaceHolder c α) :
    Continuous (surfaceHolderValue c hcover J) := by
  apply continuous_iff_continuousAt.2
  intro z
  obtain ⟨i, hi⟩ := core_cover c hcover z
  have hmap := map_core c i
  have hcoord : ContinuousOn (c i).coordinates (c i).source :=
    (c i).chart.continuousOn_extend.mono fun y hy => by
      simpa only [OpenPartialHomeomorph.extend_source] using (c i).source_subset hy
  let u := (J.val i).toBoundedContinuousFunction
  have hchart := (continuousOn_domainRead (K c i) u).comp hcoord hmap
  have heq : EqOn (surfaceHolderValue c hcover J)
      (fun x => domainRead (K c i) u ((c i).coordinates x)) (c i).source := by
    intro x hx
    change surfaceHolderValue c hcover J x = domainRead (K c i) u ((c i).coordinates x)
    rw [domainRead_of_mem _ _ (hmap hx)]
    have h := surfaceHolderValue_apply_coordinates c hcover J i ⟨_, hmap hx⟩
    rw [coordinates_left_inv_on_source c i hx] at h
    exact h
  exact ((hchart.congr heq) z hi).continuousAt ((c i).isOpen_source.mem_nhds hi)

section

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- On an inner covering atlas it suffices to compare Hölder chart values on
open interior overlaps. A chart containing the common point provides the
continuity bridge even when two trimmed cores only touch at that point. -/
theorem mem_surfaceHolder_iff_eq_on_interiorOverlaps
    (hcover : (⋃ i, (c i).innerSource) = univ) {α : ℝ≥0}
    (J : ChartHolder α (fun i => (c i).coordinateClosure)) :
    J ∈ SurfaceHolder c α ↔
      ∀ i j x (hi : x ∈ (c i).source) (hj : x ∈ (c j).source),
        x ∈ (𝓡∂ 2).interior M →
        J i ⟨(c i).coordinates x, map_core c i hi⟩ =
          J j ⟨(c j).coordinates x, map_core c j hj⟩ := by
  constructor
  · intro hJ i j x hi hj _
    have heq := mem_compatibleChartHolder_iff.mp hJ
    exact heq i j ⟨_, map_core c i hi⟩ ⟨_, map_core c j hj⟩
      ((coordinates_left_inv_on_source c i hi).trans (coordinates_left_inv_on_source c j hj).symm)
  · intro hJ
    let F (i : ι) (x : M) := domainRead (K c i) (J i).toBoundedContinuousFunction ((c i).coordinates x)
    have hcore (i : ι) : MapsTo (c i).coordinates (closure (c i).source) (K c i) :=
      fun x hx => ⟨x, hx, rfl⟩
    have hF (i : ι) : ContinuousOn (F i) (closure (c i).source) :=
      (continuousOn_domainRead _ _).comp ((c i).chart.continuousOn_extend.mono fun x hx => by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).compact_closure_source.2 hx)
        (hcore i)
    have hbridge (i k : ι) : EqOn (F i) (F k) (closure (c i).source ∩ (c k).source) := by
      let S := ((c i).source ∩ (c k).source) ∩ (𝓡∂ 2).interior M
      have hs : S ⊆ closure (c i).source ∩ (c k).source :=
        fun x hx => ⟨subset_closure hx.1.1, hx.1.2⟩
      refine Set.EqOn.of_subset_closure (s := S) ?_
        ((hF i).mono inter_subset_left) ((hF k).mono (inter_subset_right.trans subset_closure)) hs ?_
      · intro x hx
        change domainRead (K c i) (J i).toBoundedContinuousFunction ((c i).coordinates x) =
          domainRead (K c k) (J k).toBoundedContinuousFunction ((c k).coordinates x)
        rw [domainRead_of_mem _ _ (map_core c i hx.1.1), domainRead_of_mem _ _ (map_core c k hx.1.2)]
        exact hJ i k x hx.1.1 hx.1.2 hx.2
      · exact ((c k).isOpen_source.closure_inter).trans
          (closure_minimal
            (dense_surfaceInterior.open_subset_closure_inter ((c i).isOpen_source.inter (c k).isOpen_source))
            isClosed_closure)
    apply mem_compatibleChartHolder_iff.mpr
    intro i j qi qj hij
    obtain ⟨x, hxi, hqx⟩ := qi.2
    obtain ⟨y, hyj, hqy⟩ := qj.2
    have hinv (k : ι) (z : M) (hz : z ∈ closure (c k).source) :
        (c k).coordinates.symm ((c k).coordinates z) = z :=
      (c k).coordinates.left_inv (by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c k).compact_closure_source.2 hz)
    change (c i).coordinates.symm (qi : EuclideanSpace ℝ (Fin 2)) =
      (c j).coordinates.symm (qj : EuclideanSpace ℝ (Fin 2)) at hij
    rw [← hqx, ← hqy, hinv i x hxi, hinv j y hyj] at hij
    subst y
    obtain ⟨k, hxk⟩ := core_cover c hcover x
    have heq : F i x = F j x := (hbridge i k ⟨hxi, hxk⟩).trans (hbridge j k ⟨hyj, hxk⟩).symm
    change domainRead (K c i) (J i).toBoundedContinuousFunction ((c i).coordinates x) =
      domainRead (K c j) (J j).toBoundedContinuousFunction ((c j).coordinates x) at heq
    rw [hqx, hqy, domainRead_of_mem _ _ qi.2, domainRead_of_mem _ _ qj.2] at heq
    exact heq

end

section

variable [Fintype ι] [CompactSpace M]

/-- Global scalar reading is continuous linear from the atlas Hölder norm to
the supremum norm. -/
def surfaceHolderValueL (hcover : (⋃ i, (c i).innerSource) = univ) (α : ℝ≥0) :
    SurfaceHolder c α →L[ℝ] M →ᵇ ℝ := by
  let f (J : SurfaceHolder c α) : M →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨surfaceHolderValue c hcover J, continuous_surfaceHolderValue c hcover J⟩
  refine LinearMap.mkContinuous { toFun := f, map_add' := ?_, map_smul' := ?_ } 1 ?_
  · intro J J'
    ext z
    obtain ⟨i, q, rfl⟩ := core_point_cover c hcover z
    change surfaceHolderValue c hcover (J + J') ((c i).coordinates.symm q) =
      surfaceHolderValue c hcover J ((c i).coordinates.symm q) +
        surfaceHolderValue c hcover J' ((c i).coordinates.symm q)
    simp only [surfaceHolderValue_apply_coordinates, Submodule.coe_add, Pi.add_apply, HolderSpace.add_apply]
  · intro t J
    ext z
    obtain ⟨i, q, rfl⟩ := core_point_cover c hcover z
    change surfaceHolderValue c hcover (t • J) ((c i).coordinates.symm q) =
      t • surfaceHolderValue c hcover J ((c i).coordinates.symm q)
    simp only [surfaceHolderValue_apply_coordinates, Submodule.coe_smul, Pi.smul_apply, HolderSpace.smul_apply]
  · intro J
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (f := f J) (norm_nonneg _)).2
    intro z
    obtain ⟨i, q, rfl⟩ := core_point_cover c hcover z
    change ‖surfaceHolderValue c hcover J ((c i).coordinates.symm q)‖ ≤ ‖J.val‖
    rw [surfaceHolderValue_apply_coordinates]
    exact ((J.val i).norm_apply_le q).trans (norm_le_pi_norm J.val i)

@[simp] theorem surfaceHolderValueL_apply (hcover : (⋃ i, (c i).innerSource) = univ)
    {α : ℝ≥0} (J : SurfaceHolder c α) (x : M) :
    surfaceHolderValueL c hcover α J x = surfaceHolderValue c hcover J x := rfl

theorem surfaceHolderValueL_injective (hcover : (⋃ i, (c i).innerSource) = univ)
    (α : ℝ≥0) : Injective (surfaceHolderValueL c hcover α) := by
  intro J J' h
  apply Subtype.ext
  funext i
  apply HolderSpace.ext
  intro q
  have heq := DFunLike.congr_fun h ((c i).coordinates.symm (q : EuclideanSpace ℝ (Fin 2)))
  simpa only [surfaceHolderValueL_apply, surfaceHolderValue_apply_coordinates] using heq

/-- The range of the global reading consists of the continuous functions whose
pullbacks to all the closed coordinate cores are Hölder. -/
theorem mem_range_surfaceHolderValueL_iff [T2Space M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (α : ℝ≥0) (u : M →ᵇ ℝ) :
    u ∈ Set.range (surfaceHolderValueL c hcover α) ↔
      ∀ i, MemHolder α (fun q : (c i).coordinateClosure => u ((c i).coordinates.symm q)) := by
  constructor
  · rintro ⟨J, rfl⟩ i
    have heq : (fun q : (c i).coordinateClosure =>
        surfaceHolderValueL c hcover α J ((c i).coordinates.symm q)) =
        (J.val i).toBoundedContinuousFunction := by
      funext q
      simp only [surfaceHolderValueL_apply, surfaceHolderValue_apply_coordinates,
        HolderSpace.toBoundedContinuousFunction_apply]
    rw [heq]
    exact (J.val i).memHolder
  · intro hu
    let B (i : ι) : (c i).coordinateClosure →ᵇ ℝ := by
      letI := isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
      exact BoundedContinuousFunction.mkOfCompact
        ⟨fun q => u ((c i).coordinates.symm q),
          u.continuous.comp (c i).continuousOn_coordinateClosure_inverse.domRestrict⟩
    let J (i : ι) := HolderSpace.ofBoundedContinuousFunction (B i) (hu i)
    have hJ : J ∈ SurfaceHolder c α := by
      rw [mem_compatibleChartHolder_iff]
      intro i j qi qj h
      exact congrArg u h
    refine ⟨⟨J, hJ⟩, ?_⟩
    ext z
    obtain ⟨i, q, rfl⟩ := core_point_cover c hcover z
    change surfaceHolderValueL c hcover α ⟨J, hJ⟩ ((c i).coordinates.symm q) = _
    rw [surfaceHolderValueL_apply, surfaceHolderValue_apply_coordinates]
    rfl

end

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceHolderValueL
#print axioms PLaplaceGenus.DirichletHolder.surfaceHolderValueL_injective
#print axioms PLaplaceGenus.DirichletHolder.mem_range_surfaceHolderValueL_iff

#print axioms PLaplaceGenus.DirichletHolder.mem_surfaceHolder_iff_eq_on_interiorOverlaps
