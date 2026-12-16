import SurfaceInteriorChartTestLift
import SurfaceLocalVolumeForcing
import SurfaceDensityStrongWeak

noncomputable section

set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory TauCeti Matrix
open scoped NNReal ENNReal ContDiff Manifold BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "E" => ChartPlane

/-- In every coordinate subdomain the weak surface Poisson solution obeys
the actual planar divergence equation against all compactly supported
smooth tests. The conductivity already includes the area density, and
the right-hand side carries the fixed reference area density. -/
theorem surfaceDensityPoisson_chart_weakEquation
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (j : ι) (Ω : Set E) (hΩ : IsOpen Ω) (hΩj : Ω ⊆ (c j).domain)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ω) :
    let J (q : E) := WithLp.toLp 2 (C.coeff j q *ᵥ WithLp.ofLp (W1p.gradient (u.val j) q))
    (∫ q in Ω, fderiv ℝ φ q (J q)) =
      -(∫ q in Ω, Real.sqrt (reference.coeff j q).det *
        domainRead (c j).coordinateClosure (F.val j) q * φ q) := by
  intro J
  obtain ⟨σ, hσ, hσpos, hσco⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  let g := C.realizingMetric hc horient reference
  let v (q : E) := WithLp.ofLp (W1p.gradient (u.val j) q)
  let ψ := (c j).source.indicator (φ ∘ (c j).coordinates)
  obtain ⟨w, hw0, hw, hψs, hψeq, hflux⟩ := exists_surfaceInteriorChartTestLift_metricFlux
    hc horient oneLT twoFinite g σ hσ hσpos ρ hρ u j Ω hΩj v
    (Eventually.of_forall fun _ _ => rfl) φ hφ hφs
  obtain ⟨hψ, _, _⟩ := (c j).smooth_interior_ambientExtension (hc j) hφ
    (fun q hq => (hΩj (hφs hq)).1) (fun q hq => (hΩj (hφs hq)).2)
  have hcoll := surfaceVolumeForcing_eq_single_chart_of_supported_test hc horient reference hcover ρ hρ F
    w j hψ.continuous hψs hw
  have heq : (∫ q in Ω, fderiv ℝ φ q (J q)) =
      (∫ q in Ω, fderiv ℝ φ q (WithLp.toLp 2
        (σ ((c j).coordinates.symm q) • fluxVector ((2 : ℝ≥0∞).toReal) (g.coeff j q) (v q)))) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with q hq
    change fderiv ℝ φ q (WithLp.toLp 2 (C.coeff j q *ᵥ v q)) = _
    rw [hσco j q (hΩj hq), ENNReal.toReal_ofNat]
    have hqc := (c j).domain_subset_coordinateClosure (hc j) (hΩj hq)
    change _ = fderiv ℝ φ q (WithLp.toLp 2
      (Real.sqrt (C.coeff j q).det • fluxVector 2
        (linearDensityMetric (reference.coeff j q) (C.coeff j q)) (v q)))
    rw [fluxVector_two_realizingDensity (reference.posDef j q hqc) (C.posDef j q hqc)]
  have hR : (∫ q, Real.sqrt (reference.coeff j q).det *
        domainRead (c j).coordinateClosure (F.val j) q * ψ ((c j).coordinates.symm q) ∂(a).chartMeasure j) =
      ∫ q in Ω, Real.sqrt (reference.coeff j q).det *
        domainRead (c j).coordinateClosure (F.val j) q * φ q := by
    let R (q : E) := Real.sqrt (reference.coeff j q).det * domainRead (c j).coordinateClosure (F.val j) q
    calc
      _ = ∫ q, R q * φ q ∂(a).chartMeasure j := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem ((c j).domain.isOpen.measurableSet)] with q hq
        change R q * ψ ((c j).coordinates.symm q) = R q * φ q
        exact congrArg (fun y => R q * y) (hψeq hq)
      _ = ∫ q in Ω, R q * φ q ∂(a).chartMeasure j := by
        symm
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        exact Eventually.of_forall fun q hq => by
          rw [show φ q = 0 by exact notMem_support.mp (fun hn => hq (hφs (subset_tsupport φ hn))), mul_zero]
      _ = _ := by
        change (∫ q, R q * φ q ∂(volume.restrict ((c j).domain : Set E)).restrict Ω) =
          ∫ q in Ω, R q * φ q
        rw [Measure.restrict_restrict_of_subset hΩj]
  calc
    _ = _ := heq
    _ = (a).metricFluxIntegral (surfaceWeightedPartition c hc horient g σ ρ hρ).metric
        (surfaceWeightedPartition c hc horient g σ ρ hρ).weighted u.val w.val := hflux.symm
    _ = surfaceDensityFlux hc horient C ρ u.val w.val :=
      surfaceDensityFlux_eq_quadraticMetricFlux hc horient C reference hσco ρ u.val w.val
    _ = _ := (hu ⟨w, hw0⟩).trans (congrArg Neg.neg (hcoll.trans hR))

#print axioms surfaceDensityPoisson_chart_weakEquation

end PLaplaceGenus.DirichletHolder
