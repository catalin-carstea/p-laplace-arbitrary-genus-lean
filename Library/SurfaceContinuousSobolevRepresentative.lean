import SurfaceHolderRange
import SurfaceSmoothTraceValues
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Metric TauCeti
open scoped BoundedContinuousFunction NNReal ENNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := p) (a) hpTop
private abbrev core (i : ι) := (c i).coordinateClosure
local notation "E" => ChartPlane

private def holderZeroOfBoundedContinuous {X : Type*} [MetricSpace X]
    (f : X →ᵇ ℝ) : HolderSpace 0 X ℝ :=
  HolderSpace.ofBoundedContinuousFunction f ⟨2 * ‖f‖₊, fun x y => by
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change dist (f x) (f y) ≤ 2 * ‖f‖
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add
      (BoundedContinuousFunction.norm_coe_le_norm f x)
      (BoundedContinuousFunction.norm_coe_le_norm f y)).trans_eq (two_mul _).symm)⟩

omit [Fintype ι] in
/-- Continuous representatives of compatible Sobolev chart values agree
on every closed-core overlap and glue to a continuous surface value. -/
theorem exists_continuous_surface_of_chartRepresentatives
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (u : U) (g : ∀ i, (core c i) →ᵇ ℝ)
    (hg : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] domainRead (core c i) (g i)) :
    ∃ f : M → ℝ, Continuous f ∧
      (∀ i (x : core c i), f ((c i).coordinates.symm x) = g i x) ∧
      ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm := by
  let G (i : ι) := holderZeroOfBoundedContinuous (g i)
  have hG : G ∈ SurfaceHolder c 0 := by
    apply (mem_surfaceHolder_iff_eq_on_interiorOverlaps c hcover G).mpr
    intro i j x hi hj hx
    let B := (a).overlapSource i j
    let B' := (a).overlapTarget i j
    let φ := (a).transition i j
    have hn (k : ι) : ((a).domain k : Set E) ⊆ core c k := (c k).domain_subset_coordinateClosure (hc k)
    have hi' : (B : Set E) ⊆ core c i := fun _ h => hn i ((a).source_le i j h)
    have hj' : (B' : Set E) ⊆ core c j := fun _ h => hn j ((a).target_le i j h)
    have hiCont := (continuousOn_domainRead (core c i) (g i)).mono hi'
    have hjCont := (continuousOn_domainRead (core c j) (g j)).comp φ.differentiableOn.continuousOn
      (fun q hq => hj' (φ.mapsTo hq))
    have haei := ae_restrict_of_ae_restrict_of_subset ((a).source_le i j) (hg i)
    have haej := φ.ae_comp (ae_restrict_of_ae_restrict_of_subset ((a).target_le i j) (hg j))
    have hU : (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict (B : Set E)]
        (W1p.value (u.val j) : E → ℝ) ∘ φ.toFun :=
      (a).value_overlap_of_compatible hpTop u.val u.property i j
    have hF : EqOn (domainRead (core c i) (g i)) (domainRead (core c j) (g j) ∘ φ.toFun) B :=
      Measure.eqOn_open_of_ae_eq (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm haei)
        (Filter.EventuallyEq.trans hU haej)) B.isOpen hiCont hjCont
    have hq : (c i).coordinates x ∈ B := ⟨x, ⟨⟨hi, hj⟩, hx⟩, rfl⟩
    have hxInv : (c i).coordinates.symm ((c i).coordinates x) = x :=
      (c i).coordinates.left_inv (by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hi)
    have ht : φ.toFun ((c i).coordinates x) = (c j).coordinates x := by
      change (c j).coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
      rw [hxInv]
    have he := hF hq
    change domainRead (core c i) (g i) ((c i).coordinates x) =
      domainRead (core c j) (g j) (φ.toFun ((c i).coordinates x)) at he
    rw [ht, domainRead_of_mem _ _ (hi' hq),
      domainRead_of_mem _ _ (show (c j).coordinates x ∈ core c j from ⟨x, subset_closure hj, rfl⟩)] at he
    exact he
  let V : SurfaceHolder c 0 := ⟨G, hG⟩
  let f := surfaceHolderValue c hcover V
  have hRead (i : ι) (q : core c i) : f ((c i).coordinates.symm q) = g i q :=
    surfaceHolderValue_apply_coordinates c hcover V i q
  refine ⟨f, continuous_surfaceHolderValue c hcover V, hRead, fun i => ?_⟩
  filter_upwards [hg i, ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
    with q hq hq'
  have hk := (c i).domain_subset_coordinateClosure (hc i) hq'
  rw [hq, domainRead_of_mem _ _ hk]
  exact (hRead i ⟨q, hk⟩).symm

/-- With a continuous surface representative, zero Sobolev trace is zero
at every physical boundary point. -/
theorem surface_eq_zero_at_boundary_of_zeroTrace
    (hp : 1 < p) (hcover : (⋃ i, (c i).innerSource) = univ) (u : U)
    (hT : surfaceBoundaryTraceL c hc horient hp hpTop u = 0)
    {f : M → ℝ} (hf : Continuous f)
    (hu : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) :
    ∀ x ∉ (𝓡∂ 2).interior M, f x = 0 := by
  intro x hx
  have hxc : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxc
  have hxi := ((c i).mem_innerSource_iff.mp hi).1
  have hxB : (𝓡∂ 2).IsBoundaryPoint x :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).not.mp hx |> not_not.mp
  let y := ((c i).chart x).val 1
  have hyx : surfaceBoundaryModelPoint y = (c i).chart x :=
    surfaceBoundaryModelPoint_tangent ((surfaceBoundaryPoint_iff_chart_zero (hc i) hxi).mp hxB)
  have hy : y ∈ (c i).innerBoundaryWindow := ⟨x, hi, hyx.symm⟩
  let W := (c i).innerBoundaryWindow
  let b (s : ℝ) := f ((c i).chart.symm (surfaceBoundaryModelPoint s))
  have hmap : MapsTo surfaceBoundaryModelPoint W (c i).chart.target := fun s hs =>
    (c i).closedBall_subset_target (ball_subset_closedBall
      (ball_subset_ball (half_le_self (c i).radius_pos.le) ((c i).mem_innerBoundaryWindow_iff.1 hs)))
  have hb : ContinuousOn b W := hf.comp_continuousOn
    ((c i).chart.symm.continuousOn.comp continuous_surfaceBoundaryModelPoint.continuousOn hmap)
  have htr := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop u hf hu i
  rw [hT, map_zero] at htr
  have htr' : ((0 : Lp ℝ p (volume.restrict W)) : ℝ → ℝ) =ᵐ[volume.restrict W] b := htr
  have hz : b =ᵐ[volume.restrict W] 0 :=
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm htr') (Lp.coeFn_zero ℝ p (volume.restrict W))
  have hzero := (Measure.eqOn_open_of_ae_eq hz (c i).isOpen_innerBoundaryWindow hb continuousOn_const) hy
  change f ((c i).chart.symm (surfaceBoundaryModelPoint y)) = 0 at hzero
  rwa [hyx, (c i).chart.left_inv hxi] at hzero

#print axioms exists_continuous_surface_of_chartRepresentatives
#print axioms surface_eq_zero_at_boundary_of_zeroTrace

end PLaplaceGenus.DirichletHolder
