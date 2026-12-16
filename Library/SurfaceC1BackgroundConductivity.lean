import SurfaceLinearizedDNQuadraticMinimum
import SurfaceDensityBilinear
import SurfaceSmoothGradients
import BackgroundConductivity

open Set MeasureTheory TopologicalSpace Matrix
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart TauCeti
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top
local notation "Tp" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "T₂" => surfaceBoundaryTraceL c hc horient one_lt_two two_ne_top

set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A C¹ noncritical weak solution also solves the quadratic weak equation
for its own linearized conductivity. The two Sobolev representatives agree
with the same C¹ function in value. -/
theorem C1_background_weak_for_its_linearizedDensity
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    (hdf : ∀ x, mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ)) f x ≠ 0)
    (u : Vp) (z : V₂)
    (hu : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        f ∘ (c i).coordinates.symm)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        f ∘ (c i).coordinates.symm)
    (hweak : ∀ w : Vp, Tp w = 0 →
      let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) :
    let v := NoncriticalCovectors.ofC1Representative hc horient f hf hdf
    let C := SurfaceConductivityDensity.linearized hc horient
      (show 1 < p.toReal by simpa using ENNReal.toReal_strict_mono hpTop hp) g σ hσ hσpos v
    ∀ w : V₂, T₂ w = 0 → surfaceDensityFlux hc horient C ρ z.1 w.1 = 0 := by
  intro v C
  obtain ⟨s, hs, hspos, hscoord⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  obtain ⟨B, hB⟩ := exists_surfaceDensityBilinear hc horient C g hs hspos hscoord ρ hρ
  let L : V₂ →L[ℝ] ℝ := (B z.1).comp (V₂).subtypeL
  have guz := gradient_contMDiffOneAtlasSection_ae c hc horient hpTop hf u hu
  have gzz := gradient_contMDiffOneAtlasSection_ae c hc horient two_ne_top hf z hz
  have hsmooth : {w : V₂ | IsSmoothInteriorSection c hc horient two_ne_top w} ⊆ L.ker := by
    intro w hw
    obtain ⟨ψ, hψ, hψc, hψs, hwval⟩ := hw
    obtain ⟨b, hbval, _⟩ := existsUnique_smoothAtlasSection c hc horient hpTop hψ
    have hb0 := surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection c hc horient hpTop hp
      (u := b) ⟨ψ, hψ, hψc, hψs, hbval⟩
    have gb := gradient_smoothAtlasSection_ae c hc horient hpTop hψ b hbval
    have gw := gradient_smoothAtlasSection_ae c hc horient two_ne_top hψ w hwval
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    have hcompare :
        surfaceDensityFlux hc horient C ρ z.1 w.1 =
          (p.toReal - 1) * (a).metricFluxIntegral part.metric part.weighted u.1 b.1 := by
      unfold surfaceDensityFlux SobolevChartFamily.metricFluxIntegral
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [guz i, gzz i, gb i, gw i,
        ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
        with q hqu hqz hqb hqw hq
      rw [hqz, hqw, hqu, hqb]
      have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
      change ρ i ((c i).coordinates.symm q) *
          (surfaceChartCovector ψ (c i) q ⬝ᵥ
            (σ ((c i).coordinates.symm q) • conductivity p.toReal (g.coeff i q)
              (surfaceChartCovector f (c i) q)) *ᵥ surfaceChartCovector f (c i) q) =
        (p.toReal - 1) * ((ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)) *
          fluxPair p.toReal (g.coeff i q) (surfaceChartCovector f (c i) q)
            (surfaceChartCovector ψ (c i) q))
      have hn : surfaceChartCovector f (c i) q ≠ 0 := v.ne_zero i q hq'
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
        conductivity_pair_background p.toReal (g.posDef i q hq') hn]
      ring
    exact (hB z.1 w.1).trans (hcompare.trans (by rw [hweak b hb0, mul_zero]))
  have hclosed := closure_minimal hsmooth L.isClosed_ker
  intro w hw
  have hw' : w ∈ closure {w : V₂ | IsSmoothInteriorSection c hc horient two_ne_top w} := by
    rw [← ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection c hc horient hinner one_lt_two two_ne_top]
    exact hw
  have hw0 : L w = 0 := hclosed hw'
  exact (hB z.1 w.1).symm.trans hw0

#print axioms C1_background_weak_for_its_linearizedDensity

end PLaplaceGenus
