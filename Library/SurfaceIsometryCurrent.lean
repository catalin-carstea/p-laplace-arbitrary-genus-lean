import SurfaceIsometryAtlas
import SurfaceChartMetricIsometry
import SurfacePartitionPullback
import SurfaceIntrinsicMetric
import AtlasVariation
import BoundaryCurrentEquivalence

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

section

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
  [Fintype ι]
  (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N)
  (c : ι → RelativelyCompactSurfaceChart N)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) N)
  (hc' : ∀ i, ((c i).pullbackChart e.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "d" => (fun i => pullbackChart (c i) (Diffeomorph.toHomeomorph e))

omit [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N] [Fintype ι] in
include horient in
private theorem pullbackChart_isOriented
    (i j : ι) (q : ChartPlane) (hq : q ∈ ((d i).coordinateChange (d j)).source) :
    0 < (fderivWithin ℝ ((d i).coordinateChange (d j)) ((d i).coordinateChange (d j)).source q).det := by
  have hf : (⇑((d i).coordinateChange (d j)) : ChartPlane → ChartPlane) =
      ⇑((c i).coordinateChange (c j)) := funext ((c i).pullbackChart_coordinateChange_apply (c j) e.toHomeomorph)
  have hs : ((d i).coordinateChange (d j)).source = ((c i).coordinateChange (c j)).source :=
    (c i).pullbackChart_coordinateChange_source (c j) e.toHomeomorph
  rw [hf, hs]
  exact horient i j q (hs ▸ hq)

local notation "hdir" => pullbackChart_isOriented e c horient
local notation "a" => toSobolevChartFamily c hc horient
local notation "b" => toSobolevChartFamily d hc' hdir
local notation "V" => (SobolevChartFamily.compatibleSubmodule a hpTop)
local notation "W" => (SobolevChartFamily.compatibleSubmodule b hpTop)
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "S" => surfaceBoundaryTraceL d hc' hdir hp hpTop

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- An intrinsic isometry preserves the weighted p-Laplace current in
the transported atlas, with the scalar weight pulled back by the isometry.
The boundary identification agrees in each tangential chart coordinate. -/
theorem exists_isometry_atlasCurrentEquiv
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (gM : IntrinsicMetric M) (gN : IntrinsicMetric N)
    (hiso : PreservesIntrinsicMetric e.toHomeomorph gM gN)
    (σ : N → ℝ) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc gN) σ ρ hρ
    let part' := surfaceWeightedPartition d hc' hdir
      (SurfaceMetricInCharts.ofIntrinsic d hc' gM) (σ ∘ e) (ρ.pullbackSurface e)
      (by simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using ρ.pullbackSurface_isSubordinate e hρ)
    ∃ (E : V ≃L[ℝ] W) (D : BoundaryTraceSpace (p := p) c hc ≃L[ℝ] BoundaryTraceSpace (p := p) d hc'),
      (∀ f i, (boundaryTraceCoordinatesL (p := p) d hc' (D f) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
          (boundaryTraceCoordinatesL (p := p) c hc f i : ℝ → ℝ)) ∧
      (∀ f u (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ),
        (T u = f ∧ ∀ w : V, Λ (T w) = (a).metricFluxIntegral part.metric part.weighted u.1 w.1) ↔
        (S (E u) = D f ∧ ∀ w : W, (Λ.comp D.symm.toContinuousLinearMap) (S w) =
          (b).metricFluxIntegral part'.metric part'.weighted (E u).1 w.1)) := by
  intro part part'
  have hI : e.toHomeomorph ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M :=
    e.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcover' := pullbackChart_innerSource_cover c e.toHomeomorph hcover
  let E := pullbackChartSobolevEquiv e.toHomeomorph c hc hc' horient hdir hpTop hI
  obtain ⟨D, hD, hcoord⟩ := exists_pullbackChartTraceEquiv e.toHomeomorph c hc hc' horient hdir hpTop
    hp hI hcover hcover'
  let F (u w : V) := (a).metricFluxIntegral part.metric part.weighted u.1 w.1
  let G (u w : W) := (b).metricFluxIntegral part'.metric part'.weighted u.1 w.1
  have hflux (u w : V) : F u w = G (E u) (E w) := by
    unfold F G SobolevChartFamily.metricFluxIntegral
    apply Finset.sum_congr rfl
    intro i _
    have hG := intrinsicChartPlaneMetric_eqOn_domain_of_isometry e.toHomeomorph
      (e.mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0))
      (e.symm.mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0))
      gM gN hiso (c i) (d i) (hc i) rfl
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hq
    have hg := hG hq
    change part.weighted i q * fluxPair p.toReal (part.metric i q)
      (WithLp.ofLp (W1p.gradient (u.1 i) q)) (WithLp.ofLp (W1p.gradient (w.1 i) q)) =
      part'.weighted i q * fluxPair p.toReal (part'.metric i q)
      (WithLp.ofLp (W1p.gradient (u.1 i) q)) (WithLp.ofLp (W1p.gradient (w.1 i) q))
    change ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q) * _ =
      ρ.pullbackSurface e i ((d i).coordinates.symm q) * (σ ∘ e) ((d i).coordinates.symm q) * _
    rw [show part'.metric i q = part.metric i q from hg]
    simp only [SmoothPartitionOfUnity.pullbackSurface_apply, Function.comp_apply,
      pullbackChart_coordinates_symm_apply]
    change _ = ρ i (e.toHomeomorph (e.toHomeomorph.symm ((c i).coordinates.symm q))) *
      σ (e.toHomeomorph (e.toHomeomorph.symm ((c i).coordinates.symm q))) * _
    rw [e.toHomeomorph.apply_symm_apply]
  refine ⟨E, D, hcoord, ?_⟩
  exact @boundaryCurrent_witness_iff_of_equiv ↥V ↥W (BoundaryTraceSpace (p := p) c hc)
    (BoundaryTraceSpace (p := p) d hc')
    (V).addCommGroup (V).module inferInstance (W).addCommGroup (W).module inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    E D T S F G hD hflux

end

#print axioms exists_isometry_atlasCurrentEquiv

end PLaplaceGenus
