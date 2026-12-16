import AtlasExponent
import SobolevExponentUpgrade
import SurfaceTraceConverse
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus.SobolevChartFamily

/-- Chartwise improved integrability lifts a compatible Sobolev section to the
higher exponent. The canonical inclusion recovers the original section. -/
theorem exists_compatibleExponent_eq_of_memLp
    {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [∀ i, IsFiniteMeasure (volume.restrict (a.domain i : Set ChartPlane))]
    (hpTop : p ≠ ⊤) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (u : a.compatibleSubmodule (p := p) hpTop)
    (hv : ∀ i, MemLp (W1p.value (u.1 i)) q (volume.restrict (a.domain i : Set ChartPlane)))
    (hg : ∀ i, MemLp (W1p.gradient (u.1 i)) q (volume.restrict (a.domain i : Set ChartPlane))) :
    ∃ v : a.compatibleSubmodule (p := q) hqTop,
      a.compatibleExponent hpTop hqTop hpq v = u := by
  choose z hzv _ using fun i => exists_W1p_exponentUpgrade (u.1 i) (hv i) (hg i)
  have hz : z ∈ a.compatibleSubmodule (p := q) hqTop := by
    apply a.mem_compatibleSubmodule_of_value_overlap hqTop
    intro i j
    have hi := ae_mono (Measure.restrict_mono (a.source_le i j) le_rfl) (hzv i)
    have hj := ae_mono (Measure.restrict_mono (a.target_le i j) le_rfl) (hzv j)
    filter_upwards [hi, (a.transition i j).ae_comp hj,
      a.value_overlap_of_compatible hpTop u.1 u.2 i j] with x hxi hxj hx
    exact hxi.trans (hx.trans hxj.symm)
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  funext i
  apply W1p.ext_value
  apply Lp.ext
  exact (a.compatibleExponent_value hpTop hqTop hpq ⟨z, hz⟩ i).trans (hzv i)

end PLaplaceGenus.SobolevChartFamily

#print axioms PLaplaceGenus.SobolevChartFamily.exists_compatibleExponent_eq_of_memLp

open Filter Function Metric
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev H := normalHalfSpace (E := ℝ) 0

/-- Reflection removes the flat boundary when applying the interior Sobolev
embedding on the half-radius chart. -/
theorem memLp_two_value_on_innerBall
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 2) (u : W1p volume c.domain p) :
    MemLp (W1p.value u) 2
      (volume.restrict ((c.domain : Set ChartPlane) ∩ ball c.center.val (c.radius / 2))) := by
  let z := (c.normalLocalizationInnerL p) u
  let w := W1p.extendByReflectionL 0 z
  let B := ball (chartToNormalPlane c.center.val) (c.radius / 2)
  let I := (H : Set NormalPlane) ∩ B
  have hI : MeasurableSet I := H.isOpen.measurableSet.inter isOpen_ball.measurableSet
  have hdim : Module.finrank ℝ NormalPlane = 2 := by
    rw [← chartToNormalPlane.toLinearEquiv.finrank_eq]
    simp [ChartPlane]
  let r : ℝ≥0∞ := p⁻¹ - (2 : ℝ≥0∞)⁻¹
  let pstar := r⁻¹
  have hr : 0 < r := tsub_pos_of_lt (ENNReal.inv_lt_inv.mpr hp)
  have hpstar : pstar ≠ ⊤ := ENNReal.inv_ne_top.mpr hr.ne'
  have hexp : pstar⁻¹ + (Module.finrank ℝ NormalPlane : ℝ≥0∞)⁻¹ = p⁻¹ := by
    rw [hdim]
    change r⁻¹⁻¹ + (2 : ℝ≥0∞)⁻¹ = p⁻¹
    rw [inv_inv]
    exact tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr hp.le)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hr2 : r ≤ (2 : ℝ≥0∞)⁻¹ := by
    exact (tsub_le_tsub_right (ENNReal.inv_le_one.mpr hp1) ((2 : ℝ≥0∞)⁻¹)).trans (by norm_num)
  have hle : 2 ≤ pstar := by
    simpa only [pstar, inv_inv] using (ENNReal.inv_le_inv.mpr hr2)
  have hBcompact : IsCompact (closure B) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hw : MemLp (W1p.value w) 2 (volume.restrict B) :=
    W1p.memLp_value_of_isCompact_closure hpstar hexp hBcompact (by simp) hle w
  have hwI := hw.mono_measure (Measure.restrict_mono_set volume (inter_subset_right : I ⊆ B))
  have hz : W1p.value z =ᵐ[volume.restrict (H : Set NormalPlane)] W1p.value w := by
    have hrestrict : W1p.restrictL (le_top : H ≤ ⊤) w = z :=
      W1p.restrictL_extendByReflectionL 0 z
    have hv := W1p.value_restrictL_ae (le_top : H ≤ ⊤) w
    rw [hrestrict] at hv
    exact hv
  have hloc : W1p.value w =ᵐ[volume.restrict I]
      W1p.value u ∘ chartToNormalPlane.symm := by
    have hleH := Measure.restrict_mono_set volume (inter_subset_left : I ⊆ (H : Set NormalPlane))
    filter_upwards [ae_mono hleH hz, ae_mono hleH (c.value_normalLocalizationInnerL_ae u),
      ae_restrict_mem hI] with x hx hzval hxI
    exact hx.symm.trans (hzval (ball_subset_closedBall hxI.2))
  let i := chartToNormalPlane.toAffineIsometryEquiv
  have hpre : i ⁻¹' I = (c.domain : Set ChartPlane) ∩ ball c.center.val (c.radius / 2) := by
    ext x
    change (0 < (chartToNormalPlane x).fst ∧
      dist (chartToNormalPlane x) (chartToNormalPlane c.center.val) < c.radius / 2) ↔
        (dist x c.center.val < c.radius ∧ 0 < x 0) ∧ dist x c.center.val < c.radius / 2
    rw [chartToNormalPlane.dist_map]
    change (0 < x 0 ∧ dist x c.center.val < c.radius / 2) ↔ _
    constructor
    · exact fun h => ⟨⟨h.2.trans (half_lt_self c.radius_pos), h.1⟩, h.2⟩
    · exact fun h => ⟨h.1.2, h.2⟩
  have hmp := i.measurePreserving.restrict_preimage hI
  rw [hpre] at hmp
  have huv := ((memLp_congr_ae hloc).mp hwI).comp_measurePreserving hmp
  simpa [i, Function.comp_def] using huv

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.memLp_two_value_on_innerBall

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : p < 2)
local notation "a" => toSobolevChartFamily c hc horient

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The inner chart cover and quantitative overlap bounds make every compatible
subquadratic bulk value square integrable on each full chart domain. -/
theorem memLp_two_value_of_compatible
    (hcover : (⋃ j, (c j).innerSource) = univ)
    (u : (a).compatibleSubmodule (p := p) hp.ne_top) (i : ι) :
    MemLp (W1p.value (u.1 i)) 2 (volume.restrict ((c i).domain : Set ChartPlane)) := by
  let T (j : ι) : Set ChartPlane := ((c j).domain : Set ChartPlane) ∩
    ball (c j).center.val ((c j).radius / 2)
  let S (j : ι) : Set ChartPlane := ((a).overlapSource i j : Set ChartPlane) ∩
    ((a).transition i j).toFun ⁻¹' T j
  have hcover' : ((c i).domain : Set ChartPlane) = ⋃ j, S j := by
    apply Subset.antisymm
    · intro x hx
      rw [← (c i).coordinates_image_source_interior (hc i)] at hx
      obtain ⟨y, ⟨hyi, hyI⟩, rfl⟩ := hx
      have hycover : y ∈ ⋃ j, (c j).innerSource := hcover ▸ mem_univ y
      obtain ⟨j, hyj⟩ := mem_iUnion.1 hycover
      have hyjs := (c j).innerSource_subset_source hyj
      have hxU : (c i).coordinates y ∈ (a).overlapSource i j := ⟨y, ⟨⟨hyi, hyjs⟩, hyI⟩, rfl⟩
      have hchange :
          ((a).transition i j).toFun ((c i).coordinates y) = (c j).coordinates y := by
        change (c j).coordinates ((c i).coordinates.symm ((c i).coordinates y)) = _
        rw [(c i).coordinates.left_inv]
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hyi
      refine mem_iUnion_of_mem j ⟨hxU, ?_⟩
      change ((a).transition i j).toFun ((c i).coordinates y) ∈ T j
      rw [hchange]
      refine ⟨?_, ((c j).mem_innerSource_iff.1 hyj).2⟩
      rw [← (c j).coordinates_image_source_interior (hc j)]
      exact ⟨y, ⟨hyjs, hyI⟩, rfl⟩
    · exact iUnion_subset fun j x hx => (a).source_le i j hx.1
  have hS (j : ι) : MemLp (W1p.value (u.1 i)) 2 (volume.restrict (S j)) := by
    let U := (a).overlapSource i j
    let V := (a).overlapTarget i j
    let φ := (a).transition i j
    have hT : IsOpen (T j) := (c j).domain.isOpen.inter isOpen_ball
    have hSo : IsOpen (S j) :=
      φ.differentiableOn.continuousOn.isOpen_inter_preimage U.isOpen hT
    have hval : MemLp (W1p.value (u.1 j)) 2 (volume.restrict (T j)) :=
      (c j).memLp_two_value_on_innerBall hp (u.1 j)
    have hind : MemLp ((T j).indicator (W1p.value (u.1 j))) 2 volume :=
      (memLp_indicator_iff_restrict hT.measurableSet.nullMeasurableSet).mpr hval
    have hmap := map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen
      φ.differentiableOn φ.injectiveOn φ.mapsTo φ.jacobianLower_pos
      (fun x hx => (φ.jacobian_bound x hx).trans (le_abs_self _))
    have hfin : (ENNReal.ofReal φ.jacobianLower)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr φ.jacobianLower_pos).ne'
    have hindV : MemLp ((T j).indicator (W1p.value (u.1 j))) 2
        (volume.restrict (V : Set ChartPlane)) :=
      hind.mono_measure Measure.restrict_le_self
    have hmapV := MemLp.of_measure_le_smul hfin hmap hindV
    have hcomp := hmapV.comp_of_map
      (φ.differentiableOn.continuousOn.aemeasurable U.isOpen.measurableSet)
    have hSU := Measure.restrict_mono_set volume (inter_subset_left : S j ⊆ (U : Set ChartPlane))
    have hae := (a).value_overlap_of_compatible hp.ne_top u.1 u.2 i j
    apply (memLp_congr_ae ?_).mp (hcomp.mono_measure hSU)
    filter_upwards [ae_mono hSU hae, ae_restrict_mem hSo.measurableSet] with x hx hxS
    change (T j).indicator (W1p.value (u.1 j)) (φ.toFun x) = _
    have hxT : φ.toFun x ∈ T j := hxS.2
    rw [indicator_of_mem hxT]
    exact hx.symm
  apply (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mpr
  change IntegrableOn _ ((c i).domain : Set ChartPlane) volume
  rw [hcover', integrableOn_finite_iUnion]
  exact fun j => (memLp_two_iff_integrable_sq (hS j).aestronglyMeasurable).mp (hS j)

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.memLp_two_value_of_compatible

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "a" => toSobolevChartFamily c hc horient

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 180000 in
set_option synthInstance.maxHeartbeats 60000 in
set_option backward.isDefEq.respectTransparency false in
/-- Square-integrable chart gradients suffice to lift a compatible subquadratic
surface section to the quadratic space. -/
theorem exists_compatibleExponent_two_eq_of_memLp_gradient
    [hfinite : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane))]
    (hp : p < 2) (hcover : (⋃ j, (c j).innerSource) = univ)
    (u : (a).compatibleSubmodule (p := p) hp.ne_top)
    (hg : ∀ i, MemLp (W1p.gradient (u.1 i)) 2
      (volume.restrict ((a).domain i : Set ChartPlane))) :
    ∃ v : (a).compatibleSubmodule (p := 2) ENNReal.ofNat_ne_top,
      (a).compatibleExponent (p := p) (q := 2) hp.ne_top ENNReal.ofNat_ne_top hp.le v = u := by
  have hv (i : ι) : MemLp (W1p.value (u.1 i)) 2
      (volume.restrict ((a).domain i : Set ChartPlane)) :=
    memLp_two_value_of_compatible c hc horient hp hcover u i
  exact @SobolevChartFamily.exists_compatibleExponent_eq_of_memLp ι _ a p 2 _ _
    hfinite hp.ne_top ENNReal.ofNat_ne_top hp.le u hv hg

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The upgraded section lies in the same quadratic trace fiber as any
quadratic section whose inclusion lies in the original subquadratic trace fiber. -/
theorem exists_compatibleExponent_two_eq_of_memLp_gradient_in_fiber
    [hfinite : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane))]
    (hp₁ : 1 < p) (hp : p < 2) (hcover : (⋃ j, (c j).innerSource) = univ)
    (u : (a).compatibleSubmodule (p := p) hp.ne_top)
    (g : (a).compatibleSubmodule (p := 2) ENNReal.ofNat_ne_top)
    (hu : surfaceBoundaryTraceL c hc horient hp₁ hp.ne_top u =
      surfaceBoundaryTraceL c hc horient hp₁ hp.ne_top
        ((a).compatibleExponent (p := p) (q := 2) hp.ne_top ENNReal.ofNat_ne_top hp.le g))
    (hg : ∀ i, MemLp (W1p.gradient (u.1 i)) 2
      (volume.restrict ((a).domain i : Set ChartPlane))) :
    ∃ v : (a).compatibleSubmodule (p := 2) ENNReal.ofNat_ne_top,
      (a).compatibleExponent (p := p) (q := 2) hp.ne_top ENNReal.ofNat_ne_top hp.le v = u ∧
      surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) ENNReal.ofNat_ne_top v =
        surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) ENNReal.ofNat_ne_top g := by
  obtain ⟨v, hv⟩ := exists_compatibleExponent_two_eq_of_memLp_gradient c hc horient hp hcover u hg
  refine ⟨v, hv, ?_⟩
  let I := (a).compatibleExponent (p := p) (q := 2) hp.ne_top ENNReal.ofNat_ne_top hp.le
  let T := surfaceBoundaryTraceL c hc horient hp₁ hp.ne_top
  have hz : T (I (v - g)) = 0 := by
    rw [map_sub I, map_sub T, hv, hu, sub_self]
  have h₂ : 1 < (2 : ℝ≥0∞) := by norm_num
  let T₂ := surfaceBoundaryTraceL c hc horient h₂ ENNReal.ofNat_ne_top
  have hz' : T₂ (v - g) = 0 :=
    @surfaceTrace_zero_of_included_zero M ι _ _ _ _ _ c hc horient p 2 _ _ hfinite
      hp₁ h₂ hp.ne_top ENNReal.ofNat_ne_top hp.le (v - g) hz
  rw [map_sub T₂, sub_eq_zero] at hz'
  exact hz'

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_compatibleExponent_two_eq_of_memLp_gradient
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_compatibleExponent_two_eq_of_memLp_gradient_in_fiber
