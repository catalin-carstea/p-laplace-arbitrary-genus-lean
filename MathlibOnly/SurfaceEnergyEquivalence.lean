import MathlibOnly.SurfaceEnergy
import MathlibOnly.SurfaceTraceEquivalence
import SurfaceGlobalBoundaryLift
import SurfaceReducedEuler
import SurfaceIntrinsicMetric

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] [CompactSpace M] [ConnectedSpace M]
  (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ z ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source z).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (hp : 1 < p) (hpTop : p ≠ ⊤)

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "c₀" => (fun i ↦ RelativelyCompactSurfaceChart.toReleased (c i))
local notation "V" => ReleasedSections (p := p) c hc horient hpTop
local notation "T" => PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient hp hpTop

theorem bulkEnergy_eq (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (c i).source)) (u : V) :
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c₀ hc horient g₀ σ ρ hρ
    bulkEnergy c g σ ρ (sectionJets c hc horient hpTop u) =
      ∑ i, ∫ z in (c i).domain,
        part.weighted i z * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) z :=
  rfl

include hcover in
theorem reducedEnergy_eq (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (c i).source)) (u : V) :
    reducedEnergy c g σ ρ (sectionJets c hc horient hpTop u) =
      surfaceReducedEnergy hp hpTop c₀ hc horient
        (SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric) σ ρ hρ (T u) := by
  unfold reducedEnergy surfaceReducedEnergy
  apply congrArg sInf
  ext R
  constructor
  · rintro ⟨J, ⟨hJ, htrace⟩, rfl⟩
    let v := toReleasedSections c hc horient hpTop ⟨J, hJ⟩
    exact ⟨v, (sameTrace_iff c hc horient hcover hp hpTop v u).mp htrace,
      (bulkEnergy_eq c hc horient hpTop g σ ρ hρ v).symm⟩
  · rintro ⟨v, htrace, rfl⟩
    exact ⟨sectionJets c hc horient hpTop v,
      ⟨compatible_sectionJets c hc horient hpTop v,
        (sameTrace_iff c hc horient hcover hp hpTop v u).mpr htrace⟩,
      bulkEnergy_eq c hc horient hpTop g σ ρ hρ v⟩

/-- The released energy derivative equality on the original boundary trace space. -/
def ReleasedSamePDN
    (g₁ g₂ : SurfaceMetricInCharts c₀) (σ₁ σ₂ : M → ℝ) : Prop :=
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i ↦ (c i).source)),
    fderiv ℝ (surfaceReducedEnergy hp hpTop c₀ hc horient g₁ σ₁ ρ hρ) =
      fderiv ℝ (surfaceReducedEnergy hp hpTop c₀ hc horient g₂ σ₂ ρ hρ)

include hcover in
theorem sameReducedEnergy_iff (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₁ g₂ : SurfaceMetric M) (σ₁ σ₂ : M → ℝ)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hpos₁ : ∀ x, 0 < σ₁ x) (hpos₂ : ∀ x, 0 < σ₂ x) :
    SameReducedEnergy (p := p) c g₁ g₂ σ₁ σ₂ ↔
      ReleasedSamePDN c hc horient hp hpTop
        (SurfaceMetricInCharts.ofIntrinsic c₀ hc g₁.toContinuousRiemannianMetric)
        (SurfaceMetricInCharts.ofIntrinsic c₀ hc g₂.toContinuousRiemannianMetric) σ₁ σ₂ := by
  let g₁' := SurfaceMetricInCharts.ofIntrinsic c₀ hc g₁.toContinuousRiemannianMetric
  let g₂' := SurfaceMetricInCharts.ofIntrinsic c₀ hc g₂.toContinuousRiemannianMetric
  unfold SameReducedEnergy ReleasedSamePDN
  constructor
  · intro h ρ hρ
    have eq : surfaceReducedEnergy hp hpTop c₀ hc horient g₁' σ₁ ρ hρ =
        surfaceReducedEnergy hp hpTop c₀ hc horient g₂' σ₂ ρ hρ := by
      obtain ⟨R, hR⟩ := PLaplaceGenus.RelativelyCompactSurfaceChart.exists_surfaceBoundaryTrace_rightInverseL
        c₀ hc horient hp hpTop hcover
      funext f
      obtain ⟨u, rfl⟩ := hR.surjective f
      rw [← reducedEnergy_eq c hc horient hcover hp hpTop g₁ σ₁ ρ hρ u,
        ← reducedEnergy_eq c hc horient hcover hp hpTop g₂ σ₂ ρ hρ u]
      exact h ρ hρ _ (compatible_sectionJets c hc horient hpTop u)
    exact congrArg (fderiv ℝ) eq
  · intro h ρ hρ J hJ
    let u := toReleasedSections c hc horient hpTop ⟨J, hJ⟩
    have eq := surfaceReducedEnergy_eq_of_currentDiagonal (c := c₀) (p := p)
      hc horient hp hpTop hcover root hroot
      g₁' g₂' σ₁ σ₂ hσ₁ hσ₂ hpos₁ hpos₂ ρ hρ
      (fun f ↦ by rw [h ρ hρ])
    exact (reducedEnergy_eq c hc horient hcover hp hpTop g₁ σ₁ ρ hρ u).trans
      ((congrFun eq (T u)).trans (reducedEnergy_eq c hc horient hcover hp hpTop g₂ σ₂ ρ hρ u).symm)

end PLaplaceGenus.MathlibOnly
