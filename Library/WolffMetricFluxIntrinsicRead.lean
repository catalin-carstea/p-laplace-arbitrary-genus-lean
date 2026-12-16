import SurfaceDevelopingAreaChart
import SurfaceSmoothGradients

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Filter Function Set MeasureTheory Matrix TauCeti TopologicalSpace
open scoped ContDiff Manifold ENNReal BigOperators Matrix

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient

/-- Apply a chart differential to a density in Euclidean coordinates. -/
private theorem chartDifferential_apply_covector (L : E →L[ℝ] ℝ) (v : E) :
    L v = (fun k => L (EuclideanSpace.basisFun (Fin 2) ℝ k)) ⬝ᵥ WithLp.ofLp v := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v)
  simpa only [EuclideanSpace.basisFun_repr, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
    using h.symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

/-- Read the Sobolev metric-flux pairing as a single manifold differential
against the intrinsic flux relative to adapted area. The vector-density
identity is tested before contraction with the test differential. -/
theorem metricFluxIntegral_eq_intrinsicDevelopingPairing
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u w : (a).compatibleSubmodule hpTop)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hw : ∀ i, (W1p.value (w.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      φ ∘ (c i).coordinates.symm)
    (V : ∀ x : M, TangentSpace I x)
    (hV : ∀ i, ∀ᵐ q ∂volume.restrict ((c i).domain : Set E),
      let z := (I).symm q
      intrinsicInverseChartDeriv (c i) z
        (WithLp.toLp 2 (σ ((c i).coordinates.symm q) •
          fluxVector p.toReal (g.coeff i q) (WithLp.ofLp (W1p.gradient (u.val i) q)))) =
        surfaceDevelopingAreaDensity κ (c i) q • V ((c i).chart.symm z))
    (hInt : Integrable (fun x => (show ℝ from Dₘ φ x (V x)))
      (surfaceDevelopingAreaMeasure c κ ρ)) :
    (a).metricFluxIntegral (surfaceWeightedPartition c hc horient g σ ρ hρ).metric
      (surfaceWeightedPartition c hc horient g σ ρ hρ).weighted u.val w.val =
      ∫ x, (show ℝ from Dₘ φ x (V x)) ∂surfaceDevelopingAreaMeasure c κ ρ := by
  classical
  have hGrad := gradient_smoothAtlasSection_ae c hc horient hpTop hφ w hw
  rw [integral_surfaceDevelopingAreaMeasure_of_integrable c hc κ hκ ρ hInt]
  unfold SobolevChartFamily.metricFluxIntegral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [hGrad i, hV i] with q hq hv
  let z := (I).symm q
  let x := (c i).chart.symm z
  let B := fluxVector p.toReal (g.coeff i q) (WithLp.ofLp (W1p.gradient (u.val i) q))
  let L := surfaceChartDifferential φ (c i) q
  have hPair : (show ℝ from Dₘ φ x (surfaceDevelopingAreaDensity κ (c i) q • V x)) =
      σ x * fluxPair p.toReal (g.coeff i q)
        (WithLp.ofLp (W1p.gradient (u.val i) q)) (surfaceChartCovector φ (c i) q) := by
    calc
      _ = L (WithLp.toLp 2 (σ x • B)) :=
        (congrArg (fun v : TangentSpace I x => (show ℝ from Dₘ φ x v)) hv).symm
      _ = σ x * L (WithLp.toLp 2 B) := by
        change L (σ x • WithLp.toLp 2 B) = _
        rw [map_smul]
        rfl
      _ = _ := by
        rw [chartDifferential_apply_covector, dotProduct_fluxVector]
        rfl
  have hPair' : surfaceDevelopingAreaDensity κ (c i) q * (show ℝ from Dₘ φ x (V x)) =
      σ x * fluxPair p.toReal (g.coeff i q)
        (WithLp.ofLp (W1p.gradient (u.val i) q)) (surfaceChartCovector φ (c i) q) :=
    ((Dₘ φ x).map_smul (surfaceDevelopingAreaDensity κ (c i) q) (V x)).symm.trans hPair
  change (ρ i x * σ x) * fluxPair p.toReal (g.coeff i q)
    (WithLp.ofLp (W1p.gradient (u.val i) q)) (WithLp.ofLp (W1p.gradient (w.val i) q)) =
    (ρ i x * surfaceDevelopingAreaDensity κ (c i) q) * (show ℝ from Dₘ φ x (V x))
  rw [hq, mul_assoc, mul_assoc, hPair']

#print axioms metricFluxIntegral_eq_intrinsicDevelopingPairing
end PLaplaceGenus.Wolff
