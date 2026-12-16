import ReconstructionCallersAnyAtlas
import ReconstructionNoncriticalProved
import ReconstructionEffective
import QuadraticDNBridge
import SurfaceMaximalBoundaryFixingCurrent
import BoundaryFixingOrientationGlobal
import BoundaryFixingOrientationGlobalApplication
import MixedGaugeConverseMaximal
import MixedGaugeChartAlgebra
import SurfaceReducedEuler
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Common glue for the reconstruction theorems (1.1, 1.3, 1.6, 11.5)

* `glue_ofIntrinsic_isSmooth` (G0.1): a smooth `ContMDiffRiemannianMetric` has smooth chart
  coefficients on every closed chart core.
* `glueSmoothEffectiveMetric`: the effective metric `σ^{2/(2-p)} g` of smooth data is the
  continuous version of a smooth metric (`glueSmoothEffectiveMetric_toContinuous`).
* `glue_preserves_iff`, `glue_preserves_effective_iff` (G0.2, G0.3): the intrinsic isometry
  predicate is the pointwise pullback identity of the reference statements.
* `glue_reducedEnergy_eq_of_currentGraph_iff`: equivalence of the weak boundary current graphs
  of two unit-weight intrinsic metrics forces equality of the reduced energies (Euler identity
  plus minimality; no uniqueness of weak solutions is needed).
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti Bundle
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- **G0.1.** The chart coefficients of a smooth metric are smooth on the closed chart cores. -/
theorem glue_ofIntrinsic_isSmooth [T2Space M] {ι : Type*} {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _)) :
    (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric).IsSmooth :=
  fun i k l => reconstructionSmooth_ofIntrinsic_coeff_contDiffOn hc g i k l

/-- The effective metric `σ^{2/(2-p)} g` of a smooth metric and a smooth positive weight, as a
smooth metric. -/
def glueSmoothEffectiveMetric
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _))
    (p : ℝ) (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hPos : ∀ x, 0 < σ x) :
    ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _) :=
  g.rescale (fun x => σ x ^ (2 / (2 - p)))
    (hσ.rpow_const_of_ne (fun x => (hPos x).ne') _) (fun x => Real.rpow_pos_of_pos (hPos x) _)

/-- Its continuous version is the intrinsic effective metric. -/
theorem glueSmoothEffectiveMetric_toContinuous
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _))
    (p : ℝ) (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hPos : ∀ x, 0 < σ x) :
    (glueSmoothEffectiveMetric g p σ hσ hPos).toContinuousRiemannianMetric =
      IntrinsicMetric.effectiveMetric g.toContinuousRiemannianMetric p σ hσ.continuous hPos :=
  rfl

/-- **G0.2.** The intrinsic isometry predicate is the pointwise pullback identity. -/
theorem glue_preserves_iff
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _))
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) :
    PreservesIntrinsicMetric Φ.toHomeomorph g₁.toContinuousRiemannianMetric
        g₂.toContinuousRiemannianMetric ↔
      ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
        g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
          g₁.inner x v w :=
  Iff.rfl

/-- **G0.3.** The isometry predicate of the effective metrics is the pointwise rescaled pullback
identity. -/
theorem glue_preserves_effective_iff
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _))
    (s : ℝ) (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) :
    PreservesIntrinsicMetric Φ.toHomeomorph
        (IntrinsicMetric.effectiveMetric g₁.toContinuousRiemannianMetric s σ₁ hσ₁ hσ₁pos)
        (IntrinsicMetric.effectiveMetric g₂.toContinuousRiemannianMetric s σ₂ hσ₂ hσ₂pos) ↔
      ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
        σ₂ (Φ x) ^ (2 / (2 - s)) *
            g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
          σ₁ x ^ (2 / (2 - s)) * g₁.inner x v w :=
  Iff.rfl

end Smooth

section Energy

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
include hp in
/-- One half of the energy comparison: if every current graph of `g₁` is one of `g₂`, then the
reduced energy of `g₂` is at most that of `g₁`. -/
theorem glue_reducedEnergy_le_of_currentGraph_imp [CompactSpace M] [PreconnectedSpace M]
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₁ g₂ : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (h : ∀ (f : BoundaryTraceSpace (p := p) c hc) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ),
      IntrinsicCurrentGraph (intrinsicTraceFunction c hc horient hpTop hp)
          (intrinsicAtlasFlux c hc horient hpTop g₁ ρ hρ) f Λ →
        IntrinsicCurrentGraph (intrinsicTraceFunction c hc horient hpTop hp)
          (intrinsicAtlasFlux c hc horient hpTop g₂ ρ hρ) f Λ)
    (f : BoundaryTraceSpace (p := p) c hc) :
    surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₂)
        (fun _ => 1) ρ hρ f ≤
      surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
        (fun _ => 1) ρ hρ f := by
  obtain ⟨u₁, hT₁, -, -, -, hflux₁, -⟩ := surfaceReducedEnergy_spec hp hpTop c hc horient hinner
    root hroot (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1) continuous_const
    (fun _ => one_pos) ρ hρ
  obtain ⟨u₂, -, hE₂, hmin₂, -, -, -⟩ := surfaceReducedEnergy_spec hp hpTop c hc horient hinner
    root hroot (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) continuous_const
    (fun _ => one_pos) ρ hρ
  set E₁ := surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
    (fun _ => 1) ρ hρ with hE₁def
  have hg : IntrinsicCurrentGraph (intrinsicTraceFunction c hc horient hpTop hp)
      (intrinsicAtlasFlux c hc horient hpTop g₁ ρ hρ) f (fderiv ℝ E₁ f) :=
    ⟨u₁ f, hT₁ f, fun w => hflux₁ f w⟩
  obtain ⟨u, hu, hflux⟩ := h f _ hg
  have hu' : surfaceBoundaryTraceL c hc horient hp hpTop u = f := hu
  have h1 : fderiv ℝ E₁ f f = intrinsicAtlasFlux c hc horient hpTop g₂ ρ hρ u u := by
    have := hflux u
    rw [show intrinsicTraceFunction c hc horient hpTop hp u = f from hu] at this
    exact this
  have heul := surfaceReducedEnergy_euler hc horient hp hpTop hinner root hroot
    (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1) continuous_const
    (fun _ => one_pos) ρ hρ f
  have hbulk := mg_surfaceBulk_eq_metricFlux c hc horient hp hpTop
    (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) ρ hρ u
  have hle := (hE₂ f).trans_le (hmin₂ f u hu')
  have hpR : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  have hb : surfaceBulk hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₂)
      (fun _ => 1) ρ hρ u = E₁ f := by
    rw [hbulk]
    change intrinsicAtlasFlux c hc horient hpTop g₂ ρ hρ u u / p.toReal = E₁ f
    rw [← h1]
    rw [heul]
    field_simp
    rfl
  calc surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₂)
        (fun _ => 1) ρ hρ f ≤ surfaceBulk hpTop c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) ρ hρ u := hle
    _ = E₁ f := hb

include hp in
/-- Equivalent current graphs give equal reduced energies. -/
theorem glue_reducedEnergy_eq_of_currentGraph_iff [CompactSpace M] [PreconnectedSpace M]
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₁ g₂ : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (h : ∀ (f : BoundaryTraceSpace (p := p) c hc) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ),
      IntrinsicCurrentGraph (intrinsicTraceFunction c hc horient hpTop hp)
          (intrinsicAtlasFlux c hc horient hpTop g₁ ρ hρ) f Λ ↔
        IntrinsicCurrentGraph (intrinsicTraceFunction c hc horient hpTop hp)
          (intrinsicAtlasFlux c hc horient hpTop g₂ ρ hρ) f Λ) :
    surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
        (fun _ => 1) ρ hρ =
      surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₂)
        (fun _ => 1) ρ hρ := by
  funext f
  exact le_antisymm
    (glue_reducedEnergy_le_of_currentGraph_imp hc horient hp hpTop hinner root hroot g₂ g₁ ρ hρ
      (fun f Λ => (h f Λ).mpr) f)
    (glue_reducedEnergy_le_of_currentGraph_imp hc horient hp hpTop hinner root hroot g₁ g₂ ρ hρ
      (fun f Λ => (h f Λ).mp) f)

end Energy

end PLaplaceGenus

#print axioms PLaplaceGenus.glue_ofIntrinsic_isSmooth
#print axioms PLaplaceGenus.glueSmoothEffectiveMetric_toContinuous
#print axioms PLaplaceGenus.glue_preserves_iff
#print axioms PLaplaceGenus.glue_preserves_effective_iff
#print axioms PLaplaceGenus.glue_reducedEnergy_le_of_currentGraph_imp
#print axioms PLaplaceGenus.glue_reducedEnergy_eq_of_currentGraph_iff
