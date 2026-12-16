import SurfaceMixedMinimizer
import SurfaceBulkDifferential
import ReducedEnergyAtMinimizer

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
open scoped Classical
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Vq" => SobolevChartFamily.compatibleSubmodule (p := q) a hqTop
local notation "Xq" => BoundaryTraceSpace (p := q) c hc
local notation "Tq" => surfaceBoundaryTraceL c hc horient hq hqTop

include hp hinner root hroot in
set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the reduced mixed energy is the sum of the two
weak fluxes at the common minimizer. Radial integration recovers this
reduced energy from its boundary current. -/
theorem exists_surfaceMixedCurrent
    (g : SurfaceMetricInCharts c) (σp σq : M → ℝ)
    (hσp : Continuous σp) (hσq : Continuous σq)
    (hposp : ∀ x, 0 < σp x) (hposq : ∀ x, 0 < σq x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let partP := surfaceWeightedPartition c hc horient g σp ρ hρ
    let partQ := surfaceWeightedPartition c hc horient g σq ρ hρ
    let _ : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
      fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
    let J : Vq →L[ℝ] Vp := (a).compatibleExponent hpTop hqTop hpq
    let EP := surfaceBulk hpTop c hc horient g σp ρ hρ
    let EQ := surfaceBulk hqTop c hc horient g σq ρ hρ
    let E (v : Vq) := EQ v + EP (J v)
    let reduced (f : Xq) := sInf (E '' {v | Tq v = f})
    ∃ (u : Xq → Vq) (Λ : Xq → Xq →L[ℝ] ℝ),
      (∀ f, Tq (u f) = f ∧ ∀ v, Tq v = f → E (u f) ≤ E v) ∧
      (∀ f w, Λ f (Tq w) =
        (a).metricFluxIntegral partQ.metric partQ.weighted (u f).1 w.1 +
        (a).metricFluxIntegral partP.metric partP.weighted (J (u f)).1 (J w).1) ∧
      (∀ f, HasFDerivAt reduced (Λ f) f) ∧
      ∀ f, reduced f = ∫ t in (0 : ℝ)..1, Λ (t • f) f := by
  intro partP partQ inst J EP EQ E reduced
  have hex (f : Xq) : ∃ u : Vq, Tq u = f ∧ ∀ v, Tq v = f → E u ≤ E v :=
    (existsUnique_surfaceMixedEnergy_traceFiber hp hpTop hq hqTop hpq c hc horient
      hinner root hroot g σp σq hσp hσq hposp hposq ρ hρ f).exists
  choose u hu using hex
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hq hqTop hinner
  obtain ⟨Lq, hsQ, hfQ, hdQ, hzeroQ⟩ :=
    exists_surfaceBulk_hasStrictFDerivAt hq hqTop c hc horient g σq hσq hposq ρ hρ
  obtain ⟨Lp, hsP, hfP, hdP, hzeroP⟩ :=
    exists_surfaceBulk_hasStrictFDerivAt hp hpTop c hc horient g σp hσp hposp ρ hρ
  let L (v : Vq) := Lq v + (Lp (J v)).comp J
  have hD (v : Vq) : HasFDerivAt E (L v) v :=
    (hdQ v).hasFDerivAt.add ((hdP (J v)).hasFDerivAt.comp v J.hasFDerivAt)
  have hSupport (v w : Vq) : L v (w - v) ≤ E w - E v := by
    change Lq v (w - v) + Lp (J v) (J (w - v)) ≤
      (EQ w + EP (J w)) - (EQ v + EP (J v))
    rw [J.map_sub, add_sub_add_comm]
    exact add_le_add (hsQ v w) (hsP (J v) (J w))
  have hNonneg (v : Vq) : 0 ≤ E v := by
    have hQ := (surfaceBulk_properties hq hqTop c hc horient g σq hσq hposq ρ hρ).2.1
    have hP := (surfaceBulk_properties hp hpTop c hc horient g σp hσp hposp ρ hρ).2.1
    exact add_nonneg (hQ v) (hP (J v))
  have hzero : E 0 = 0 := by
    change EQ 0 + EP (J 0) = 0
    rw [map_zero]
    exact (congrArg₂ (· + ·) hzeroQ hzeroP).trans (add_zero _)
  obtain ⟨Λ, hpair, hd, hint⟩ :=
    exists_boundaryCurrent_and_integral_of_bulk_support hR (fun f => (hu f).1)
      (fun f => (hu f).2) hD hSupport hNonneg hzero
  refine ⟨u, Λ, hu, ?_, hd, hint⟩
  intro f w
  exact (hpair f w).trans (congrArg₂ (· + ·) (hfQ (u f) w) (hfP (J (u f)) (J w)))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceMixedCurrent
