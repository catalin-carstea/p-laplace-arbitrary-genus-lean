import BoundaryOverlapSpace
import BoundaryCurrent
import SurfaceAtlasBoundaryTrace
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

open Function MeasureTheory Set
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
variable {ι : Type*} (c : ι → RelativelyCompactSurfaceChart M)
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def boundaryValueL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    fractionalTraceGraph p →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (fractionalTraceGraph p).subtypeL

private noncomputable def boundaryPairL (i j : ι) :
    (ι → fractionalTraceGraph p) →L[ℝ]
      (Lp ℝ p (volume : Measure ℝ) × Lp ℝ p (volume : Measure ℝ)) :=
  ((boundaryValueL p).comp (ContinuousLinearMap.proj i)).prod
    ((boundaryValueL p).comp (ContinuousLinearMap.proj j))

include hc in
private theorem exists_innerBoundaryConstraint (i j : ι) :
    ∃ K : Submodule ℝ (Lp ℝ p (volume : Measure ℝ) × Lp ℝ p (volume : Measure ℝ)),
      IsClosed K.carrier ∧ ∀ f, f ∈ K ↔
        (f.1 : ℝ → ℝ) =ᵐ[volume.restrict ((c i).innerBoundaryOverlap (c j))]
          (f.2 : ℝ → ℝ) ∘ surfaceBoundaryTransition (c i).chart (c j).chart :=
  exists_closed_boundaryOverlapSubmodule (hc i) (hc j)
    ((c i).isOpen_innerBoundaryOverlap (c j)) ((c i).innerBoundaryOverlap_subset (c j))

/-- Fractional representatives whose restrictions agree on every inner
boundary chart overlap. -/
noncomputable def compatibleBoundarySubmodule : Submodule ℝ (ι → fractionalTraceGraph p) :=
  ⨅ i : ι, ⨅ j : ι, (exists_innerBoundaryConstraint c hc (p := p) i j).choose.comap
    (boundaryPairL (p := p) i j).toLinearMap

theorem mem_compatibleBoundarySubmodule (f : ι → fractionalTraceGraph p) :
    f ∈ compatibleBoundarySubmodule (p := p) c hc ↔
      ∀ i j, ∀ᵐ y ∂(volume.restrict ((c i).innerBoundaryOverlap (c j))),
        (f i).1.1 y = (f j).1.1 (surfaceBoundaryTransition (c i).chart (c j).chart y) := by
  simp only [compatibleBoundarySubmodule, Submodule.mem_iInf, Submodule.mem_comap]
  exact forall₂_congr fun i j => (exists_innerBoundaryConstraint c hc (p := p) i j).choose_spec.2 _

theorem isClosed_compatibleBoundarySubmodule :
    IsClosed (compatibleBoundarySubmodule (p := p) c hc : Set (ι → fractionalTraceGraph p)) := by
  change IsClosed (↑(⨅ i : ι, ⨅ j : ι, (exists_innerBoundaryConstraint c hc (p := p) i j).choose.comap
    (boundaryPairL (p := p) i j).toLinearMap) : Set (ι → fractionalTraceGraph p))
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (exists_innerBoundaryConstraint c hc (p := p) i j).choose_spec.1.preimage
      (boundaryPairL (p := p) i j).continuous

variable [Fintype ι]

instance : CompleteSpace (compatibleBoundarySubmodule (p := p) c hc) :=
  (isClosed_compatibleBoundarySubmodule (p := p) c hc).completeSpace_coe

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] in
private theorem windowRestrict_le (i : ι) :
    (volume : Measure ℝ).restrict (c i).innerBoundaryWindow ≤ (1 : ℝ≥0∞) • volume := by
  simpa only [one_smul] using Measure.restrict_le_self

private noncomputable def boundaryRestrictionsL :
    (compatibleBoundarySubmodule (p := p) c hc) →L[ℝ]
      (∀ i, Lp ℝ p ((volume : Measure ℝ).restrict (c i).innerBoundaryWindow)) :=
  ContinuousLinearMap.pi fun i =>
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (windowRestrict_le c i)).comp
      ((boundaryValueL p).comp
        ((ContinuousLinearMap.proj i).comp (compatibleBoundarySubmodule (p := p) c hc).subtypeL))

omit [Fintype ι] in
private theorem coe_boundaryRestrictionsL
    (f : compatibleBoundarySubmodule (p := p) c hc) (i : ι) :
    (boundaryRestrictionsL (p := p) c hc f i : ℝ → ℝ) =ᵐ[volume.restrict (c i).innerBoundaryWindow] (f.1 i).1.1 :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (windowRestrict_le c i) (f.1 i).1.1

/-- Representatives of the zero boundary function vanish on all inner
chart windows. -/
noncomputable def boundaryNullSubmodule :
    Submodule ℝ (compatibleBoundarySubmodule (p := p) c hc) :=
  (boundaryRestrictionsL (p := p) c hc).ker

instance : IsClosed (boundaryNullSubmodule (p := p) c hc).carrier :=
  (boundaryRestrictionsL (p := p) c hc).isClosed_ker

/-- The fractional trace space described by the inner boundary chart
windows, with the quotient of the finite product norm. -/
abbrev BoundaryTraceSpace :=
  BoundaryTrace (V := ↥(compatibleBoundarySubmodule (p := p) c hc))
    (boundaryNullSubmodule (p := p) c hc)

@[instance_reducible]
private noncomputable def boundaryProductNormedAddCommGroup :
    NormedAddCommGroup (ι → fractionalTraceGraph p) :=
  @Pi.normedAddCommGroup ι _ _ (fun _ => (fractionalTraceGraph p).normedAddCommGroup)

attribute [local instance] boundaryProductNormedAddCommGroup

@[instance_reducible]
private noncomputable def boundaryRepsNormedAddCommGroup :
    NormedAddCommGroup ↥(compatibleBoundarySubmodule (p := p) c hc) :=
  (compatibleBoundarySubmodule (p := p) c hc).normedAddCommGroup

attribute [local instance] boundaryRepsNormedAddCommGroup

noncomputable instance : NormedAddCommGroup (BoundaryTraceSpace (p := p) c hc) :=
  @Submodule.Quotient.normedAddCommGroup _ (boundaryRepsNormedAddCommGroup (p := p) c hc).toSeminormedAddCommGroup
    ℝ inferInstance (compatibleBoundarySubmodule (p := p) c hc).module
    (boundaryNullSubmodule (p := p) c hc) ((boundaryRestrictionsL (p := p) c hc).isClosed_ker)

noncomputable instance : NormedSpace ℝ (BoundaryTraceSpace (p := p) c hc) :=
  @Submodule.Quotient.normedSpace _ (boundaryRepsNormedAddCommGroup (p := p) c hc).toSeminormedAddCommGroup
    ℝ inferInstance (compatibleBoundarySubmodule (p := p) c hc).module
    (boundaryNullSubmodule (p := p) c hc) ℝ inferInstance inferInstance inferInstance inferInstance

instance completeSpace_boundaryTraceSpace :
    CompleteSpace (BoundaryTraceSpace (p := p) c hc) :=
  @Submodule.Quotient.completeSpace _ (boundaryRepsNormedAddCommGroup (p := p) c hc).toSeminormedAddCommGroup
    ℝ inferInstance (compatibleBoundarySubmodule (p := p) c hc).module
    (boundaryNullSubmodule (p := p) c hc) inferInstance

/-- The quotient map from compatible fractional representatives. -/
noncomputable def boundaryTraceMkL :
    (compatibleBoundarySubmodule (p := p) c hc) →L[ℝ] BoundaryTraceSpace (p := p) c hc :=
  (boundaryNullSubmodule (p := p) c hc).mkQL

/-- A boundary trace determines a well-defined restricted Lp value in
every inner window. -/
noncomputable def boundaryTraceCoordinatesL :
    BoundaryTraceSpace (p := p) c hc →L[ℝ]
      (∀ i, Lp ℝ p ((volume : Measure ℝ).restrict (c i).innerBoundaryWindow)) :=
  (boundaryNullSubmodule (p := p) c hc).liftQL (boundaryRestrictionsL (p := p) c hc) le_rfl

theorem boundaryTraceCoordinatesL_injective :
    Injective (boundaryTraceCoordinatesL (p := p) c hc) := by
  change Injective (boundaryTraceCoordinatesL (p := p) c hc).toLinearMap
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot' _ _ rfl

theorem coe_boundaryTraceCoordinatesL_mk
    (f : compatibleBoundarySubmodule (p := p) c hc) (i : ι) :
    (boundaryTraceCoordinatesL (p := p) c hc (boundaryTraceMkL (p := p) c hc f) i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow] (f.1 i).1.1 :=
  coe_boundaryRestrictionsL (p := p) c hc f i

theorem boundaryTraceMkL_eq_iff
    (f g : compatibleBoundarySubmodule (p := p) c hc) :
    boundaryTraceMkL (p := p) c hc f = boundaryTraceMkL (p := p) c hc g ↔
      ∀ i, ((f.1 i).1.1 : ℝ → ℝ) =ᵐ[volume.restrict (c i).innerBoundaryWindow] (g.1 i).1.1 := by
  constructor
  · intro h i
    have h' := congrArg (fun v => boundaryTraceCoordinatesL (p := p) c hc v i) h
    filter_upwards [coe_boundaryTraceCoordinatesL_mk c hc f i,
      coe_boundaryTraceCoordinatesL_mk c hc g i] with y hf hg
    rw [← hf, ← hg, h']
  · intro h
    apply boundaryTraceCoordinatesL_injective (p := p) c hc
    funext i
    exact Lp.ext ((coe_boundaryTraceCoordinatesL_mk c hc f i).trans
      ((h i).trans (coe_boundaryTraceCoordinatesL_mk c hc g i).symm))

/-- Multiplying a chart representative by a function that vanishes off the
inner window descends to an operator on the boundary trace space. -/
theorem exists_boundaryWindowCutoffL (i : ι) {ψ : ℝ → ℝ}
    (hψ : ∀ y ∉ (c i).innerBoundaryWindow, ψ y = 0)
    (A : fractionalTraceGraph p →L[ℝ] fractionalTraceGraph p)
    (hA : ∀ f : fractionalTraceGraph p, ((A f).1.1 : ℝ → ℝ) =ᵐ[volume] fun y => ψ y * f.1.1 y) :
    ∃ C : BoundaryTraceSpace (p := p) c hc →L[ℝ] fractionalTraceGraph p,
      ∀ f : compatibleBoundarySubmodule (p := p) c hc,
        C (boundaryTraceMkL (p := p) c hc f) = A (f.1 i) := by
  let E : (compatibleBoundarySubmodule (p := p) c hc) →L[ℝ] fractionalTraceGraph p :=
    A.comp ((ContinuousLinearMap.proj i).comp (compatibleBoundarySubmodule (p := p) c hc).subtypeL)
  have hE : boundaryNullSubmodule (p := p) c hc ≤ E.ker := by
    intro f hf
    have hres : boundaryRestrictionsL (p := p) c hc f = 0 := hf
    have hresi : boundaryRestrictionsL (p := p) c hc f i = 0 := congrFun hres i
    have hfi : ((f.1 i).1.1 : ℝ → ℝ) =ᵐ[volume.restrict (c i).innerBoundaryWindow] 0 :=
      (coe_boundaryRestrictionsL c hc f i).symm.trans
        (by rw [hresi]; exact Lp.coeFn_zero ℝ p (volume.restrict (c i).innerBoundaryWindow))
    have hwin := (ae_restrict_iff' (c i).isOpen_innerBoundaryWindow.measurableSet).1 hfi
    change A (f.1 i) = 0
    apply fractionalTraceGraph_ext_first
    apply Lp.ext
    filter_upwards [hA (f.1 i), hwin, Lp.coeFn_zero (E := ℝ) (p := p) (μ := volume)]
      with y hcut hy hz
    change (A (f.1 i)).1.1 y = (0 : Lp ℝ p (volume : Measure ℝ)) y
    change y ∈ (c i).innerBoundaryWindow → (f.1 i).1.1 y = 0 at hy
    change (0 : Lp ℝ p (volume : Measure ℝ)) y = 0 at hz
    by_cases hyw : y ∈ (c i).innerBoundaryWindow
    · rw [hcut, hy hyw, mul_zero, hz]
    · rw [hcut, hψ y hyw, zero_mul, hz]
  exact ⟨(boundaryNullSubmodule (p := p) c hc).liftQL E hE, fun _ => rfl⟩


variable [T2Space M]

section SurfaceTrace

variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
variable (hp : 1 < p) (hpTop : p ≠ ⊤)

set_option maxHeartbeats 2800000 in
private noncomputable def surfaceBoundaryRepresentativesL :
    ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) →L[ℝ] compatibleBoundarySubmodule (p := p) c hc :=
  ((atlasFractionalTraceL c hc horient hp hpTop).comp ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop).subtypeL).codRestrict _
    (fun u => (mem_compatibleBoundarySubmodule c hc _).2
      (atlasFractionalTraceL_compatible c hc horient hp hpTop u.1 u.2))

/-- Take the fractional traces in the chart windows and then form their
class in the surface boundary space. -/
noncomputable def surfaceBoundaryTraceL :
    ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) →L[ℝ] BoundaryTraceSpace (p := p) c hc :=
  (boundaryTraceMkL (p := p) c hc).comp (surfaceBoundaryRepresentativesL c hc horient hp hpTop)

set_option maxHeartbeats 2000000 in
theorem coe_surfaceBoundaryTraceL_ae (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) (i : ι) :
    (boundaryTraceCoordinatesL (p := p) c hc (surfaceBoundaryTraceL c hc horient hp hpTop u) i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow] ((c i).chartFractionalTraceL hp hpTop (u.1 i)).1.1 :=
  coe_boundaryTraceCoordinatesL_mk c hc (surfaceBoundaryRepresentativesL c hc horient hp hpTop u) i

set_option maxHeartbeats 3000000 in
include hp in
/-- The bounded fractional atlas trace descends to the boundary space. -/
theorem exists_boundaryTraceL :
    ∃ T : ((toSobolevChartFamily c hc horient).Sections (p := p)) →L[ℝ] (ι → fractionalTraceGraph p),
      ∃ Q : ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) →L[ℝ] BoundaryTraceSpace (p := p) c hc,
        ∀ u i, (boundaryTraceCoordinatesL (p := p) c hc (Q u) i : ℝ → ℝ)
          =ᵐ[volume.restrict (c i).innerBoundaryWindow] (T u.1 i).1.1 :=
  ⟨atlasFractionalTraceL c hc horient hp hpTop, surfaceBoundaryTraceL c hc horient hp hpTop,
    coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop⟩

end SurfaceTrace

set_option maxHeartbeats 850000 in
/-- A compact smooth surface admits a finite chart description of its
fractional boundary space and its bounded Sobolev trace. The inner
half-radius sources of the same charts cover the surface. -/
theorem exists_finite_surfaceBoundaryTraceL [CompactSpace M]
    (e : M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hsource : ∀ x, x ∈ (e x).source) (hatlas : ∀ x, e x ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ x y, ∀ q ∈ ((𝓡∂ 2).extendCoordChange (e x) (e y)).source,
      0 < (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange (e x) (e y))
        ((𝓡∂ 2).extendCoordChange (e x) (e y)).source q).det)
    (anchor : M) (hp : 1 < p) (hpTop : p ≠ ⊤) :
    ∃ (s : Finset M) (charts : (i : s) → RelativelyCompactSurfaceChart M),
      anchor ∈ s ∧ (⋃ i, (charts i).innerSource) = univ ∧
      ∃ (ha : ∀ i, (charts i).chart ∈ atlas (EuclideanHalfSpace 2) M)
        (hsign : ∀ i j, ∀ q ∈ ((charts i).coordinateChange (charts j)).source,
          0 < (fderivWithin ℝ ((charts i).coordinateChange (charts j))
            ((charts i).coordinateChange (charts j)).source q).det),
      let a := toSobolevChartFamily charts ha hsign
      ∃ T : (a.Sections (p := p)) →L[ℝ] ((i : s) → fractionalTraceGraph p),
        ∃ Q : (a.compatibleSubmodule hpTop) →L[ℝ] BoundaryTraceSpace (p := p) charts ha,
          ∀ u i, (boundaryTraceCoordinatesL charts ha (Q u) i : ℝ → ℝ)
            =ᵐ[volume.restrict (charts i).innerBoundaryWindow] (T u.1 i).1.1 := by
  obtain ⟨s, hs, charts, he, _, _, hcover⟩ := exists_finite_surfaceCharts_innerSource e hsource anchor
  have ha (i : s) : (charts i).chart ∈ atlas (EuclideanHalfSpace 2) M :=
    he i ▸ hatlas i.val
  have hsign (i j : s) : ∀ q ∈ ((charts i).coordinateChange (charts j)).source,
      0 < (fderivWithin ℝ ((charts i).coordinateChange (charts j))
        ((charts i).coordinateChange (charts j)).source q).det := by
    simpa only [coordinateChange, he i, he j] using horient i.val j.val
  exact ⟨s, charts, hs, hcover, ha, hsign, exists_boundaryTraceL charts ha hsign hp hpTop⟩

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.completeSpace_boundaryTraceSpace
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.boundaryTraceMkL_eq_iff
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_boundaryWindowCutoffL
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.coe_surfaceBoundaryTraceL_ae
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_boundaryTraceL
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_finite_surfaceBoundaryTraceL

end PLaplaceGenus
