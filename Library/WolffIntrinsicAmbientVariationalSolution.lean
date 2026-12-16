import WolffIntrinsicAmbientSolution
import WolffConformalOriginalRead
import SurfaceNoncriticalFluxSmooth
import SurfaceHolderApproximationGeometry
import SurfaceIntrinsicConformalGram
import SurfaceSmoothIntrinsicMetricRead

noncomputable section

set_option cleanup.letToHave false

set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Bundle Function MeasureTheory Set Topology TopologicalSpace TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Gradient Manifold Matrix Matrix.Norms.Elementwise

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)] [ConnectedSpace M] [Fintype ι]

/-- The original variational minimizer represents the restriction of the same ambient solution. -/
theorem Data.exists_intrinsicAmbientVariationalSolution
    (d : Data M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (logFactor : U → ℝ) (hlogFactor : ContMDiff IA IR ∞ logFactor)
    (weight : M → ℝ) (hWeight : ContMDiff HS IR ∞ weight) (hPos : ∀ x, 0 < weight x)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (gM : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let jU (x : M) : U := ⟨d.inclusion x,hU (mem_range_self x)⟩
    let K := κ ∘ jU
    (∀ i q, q ∈ (c i).domain → 0 < (surfaceDevelopingJacobian K (c i) q).det) →
    (∀ x (v w : TangentSpace HS x), gM.toContinuousRiemannianMetric.inner x v w =
      Real.exp (2 * logFactor (jU x)) * @inner ℝ E _ (mfderiv HS IA K x v) (mfderiv HS IA K x w)) →
    let g := SurfaceMetricInCharts.ofIntrinsic c hc gM.toContinuousRiemannianMetric
    let a := toSobolevChartFamily c hc ho
    let part := surfaceWeightedPartition c hc ho g weight ρ hρ
    let T : a.compatibleSubmodule hpTop →L[ℝ] BoundaryTraceSpace (p := p) c hc :=
      surfaceBoundaryTraceL c hc ho hp hpTop
    let bulk (u : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set E),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.val i) x
    ∃ (gU : ContMDiffRiemannianMetric IA ∞ E (TangentSpace IA : U → Type _)) (σ : U → ℝ),
      ContMDiff IA IR ∞ σ ∧ (∀ y, 0 < σ y) ∧ (∀ x, σ (jU x) = weight x) ∧
      (∀ x (v w : TangentSpace HS x),
        gU.inner (jU x) (mfderiv HS IA jU x v) (mfderiv HS IA jU x w) = gM.inner x v w) ∧
      (∀ y (v w : TangentSpace IA y), gU.inner y v w =
        Real.exp (2 * logFactor y) * @inner ℝ E _ (mfderiv IA IA κ y v) (mfderiv IA IA κ y w)) ∧
      ∃ (W : Opens d.Space) (hWU : W ≤ U) (u : W → ℝ) (hW : range d.inclusion ⊆ W),
        ContMDiff IA IR ∞ u ∧ (∀ y, mfderiv IA IR u y ≠ 0) ∧
        (let j (x : M) : W := ⟨d.inclusion x,hW (mem_range_self x)⟩
         letI : RiemannianBundle (TangentSpace HS : M → Type _) := ⟨gM.toRiemannianMetric⟩
         ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ ‖mgradient HS (u ∘ j) x‖) ∧
        (let l (y : W) : U := ⟨y.val,hWU y.property⟩
        ∀ (O : Opens E) (r : E → W), ContMDiffOn IA IA ∞ r O →
          let P (q : E) := euclideanJacobian (fderiv ℝ (κ ∘ l ∘ r) q)
          (∀ q ∈ O, 0 < (P q).det) →
          let G (q : E) := Real.exp (2 * logFactor (l (r q))) • ((P q)ᵀ * P q)
          ∀ q ∈ O, coordinateDivergence (fun z => WithLp.toLp 2
            (σ (l (r z)) • fluxVector p.toReal (G z) (WithLp.ofLp (gradient (u ∘ r) z)))) q = 0) ∧
        let j (x : M) : W := ⟨d.inclusion x,hW (mem_range_self x)⟩
        let f := u ∘ j
        ∃ v : a.compatibleSubmodule hpTop, ContMDiff HS IR ∞ f ∧
          (∀ x, mfderiv HS IR f x ≠ 0) ∧
          (∀ i, (W1p.value (v.val i) : E → ℝ) =ᵐ[a.chartMeasure i] f ∘ (c i).coordinates.symm) ∧
          (∀ i, ∀ᵐ q ∂a.chartMeasure i,
            WithLp.ofLp (W1p.gradient (v.val i) q) = surfaceChartCovector f (c i) q) ∧
          (∀ w : a.compatibleSubmodule hpTop, T w = T v → bulk v ≤ bulk w) ∧
          (∀ w : a.compatibleSubmodule hpTop, T w = 0 →
            a.metricFluxIntegral part.metric part.weighted v.val w.val = 0) := by
  intro jU K hP hMetric g a part T bulk
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp
  obtain ⟨gU,σ,hσ,hσpos,hσread,hgRead,hChartU,W,hWU,u,hW,hu,hNZ,hFloor,hStrong⟩ :=
    d.exists_intrinsicAmbientConformalSolution hpR U hU κ hκ hImm logFactor hlogFactor
      gM weight hWeight hPos hMetric
  have hjU : ContMDiff HS IA ∞ jU := fun x =>
    ((ContMDiffAt.subtypeVal_comp_iff U jU x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  have hSmooth (i : ι) : ContDiffOn ℝ ∞ (g.coeff i) (c i).domain :=
    (contDiffOn_intrinsicChartPlaneMetric_of_smooth gM (c i) (hc i)).mono
      (((c i).domain_subset_coordinateClosure (hc i)).trans (c i).coordinateClosure_subset_extendedTarget)
  have hChart (i : ι) (q : E) (_ : q ∈ (c i).domain) :
      let P := surfaceDevelopingJacobian K (c i) q
      g.coeff i q = Real.exp (2 * logFactor (jU ((c i).coordinates.symm q))) • (Pᵀ * P) :=
    intrinsicChartPlaneMetric_eq_conformal_developingGram gM.toContinuousRiemannianMetric
      K (hκ.comp hjU) (logFactor ∘ jU) hMetric (c i) q
  let j (x : M) : W := ⟨d.inclusion x,hW (mem_range_self x)⟩
  let f := u ∘ j
  obtain ⟨hf,hdf,hDiv⟩ := d.originalConformalRead_of_ambient p.toReal U hU κ hκ σ logFactor
    W hWU u hW hu hNZ hStrong c hc g hP hChart
  have hSame : σ ∘ jU = weight := funext hσread
  have hDivWeight (i : ι) (q : E) (hq : q ∈ (c i).domain) :
      coordinateDivergence (weightedSurfaceChartFlux c p.toReal g weight (surfaceChartCovector f ∘ c) i) q = 0 :=
    Eq.mp (congrArg (fun σ₀ : M → ℝ => coordinateDivergence
      (weightedSurfaceChartFlux c p.toReal g σ₀ (surfaceChartCovector f ∘ c) i) q = 0) hSame)
      (hDiv i q hq)
  have hDiff (i : ι) :=
    (contDiffOn_weightedSurfaceChartFlux_of_noncritical c hc hpR g hSmooth weight hWeight hPos
      f hf hdf i).differentiableOn one_ne_zero
  obtain ⟨v,hv,hDv,hMin,hWeak,_⟩ :=
    exists_noncriticalTraceSeed_of_strong c hc ho hCover hp hpTop g weight hWeight.continuous hPos ρ hρ
      f hf hdf hDiff hDivWeight
  exact ⟨gU,σ,hσ,hσpos,hσread,hgRead,hChartU,W,hWU,u,hW,hu,hNZ,hFloor,hStrong,v,hf,hdf,hv,hDv,hMin,hWeak⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_intrinsicAmbientVariationalSolution
