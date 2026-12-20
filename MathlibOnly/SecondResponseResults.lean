import MathlibOnly.ResponseEquivalence
import Proof.Glue.Immersion16

noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Filter Set
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.MathlibOnly

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

theorem theorem_1_6
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g₁ g₂ : SurfaceMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (c i).source))
    (f : LocalJets c p) (hf : CompatibleJets c f ∧ IsSmoothTrace c f)
    (hnoncritical : ∃ (u : LocalJets c p) (F : M → ℝ),
      CompatibleJets c u ∧ SameTrace c u f ∧ IsWeakSolution c g₁ (fun _ ↦ 1) ρ u ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      Represents c u F)
    (hresponse : ∀ k : LocalJets c p, CompatibleJets c k → IsSmoothTrace c k → ∃ r : ℝ,
      Tendsto (secondQuotient c g₁ (fun _ ↦ 1) ρ f k) (𝓝[≠] 0) (𝓝 r) ∧
      Tendsto (secondQuotient c g₂ (fun _ ↦ 1) ρ f k) (𝓝[≠] 0) (𝓝 r)) :
    Theorem16 c hc horient hcover root hroot hbd hp hpTop hp₂ g₁ g₂ ρ hρ f hf hnoncritical hresponse := by
  let c₀ := fun i ↦ (c i).toReleased
  let T := PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient hp hpTop
  let jets := sectionJets c hc horient hpTop
  let f₀ := toReleasedSections c hc horient hpTop ⟨f, hf.1⟩
  have hf₀ := (isSmoothTrace_iff c hc horient hcover hp hpTop f₀).mp hf.2
  have htr := sameTrace_iff c hc horient hcover hp hpTop
  have hzero (v : ReleasedSections c hc horient hpTop) : SameTrace c (jets v) 0 ↔ T v = 0 := by
    have h := htr v 0
    have hz : jets (0 : ReleasedSections c hc horient hpTop) = 0 := rfl
    change SameTrace c (jets v) (jets 0) ↔ T v = T 0 at h
    rw [hz, map_zero] at h
    exact h
  unfold Theorem16
  apply PLaplaceGenus.Glue.recoverMetricFromSecondResponses c₀ hc horient hcover root hroot hbd hp hpTop hp₂ g₁ g₂ ρ hρ (T f₀) hf₀
  · obtain ⟨u, F, hu, htrace, hweak, hF, hdiff, hrep⟩ := hnoncritical
    let u₀ := toReleasedSections c hc horient hpTop ⟨u, hu⟩
    refine ⟨u₀, F, (htr u₀ f₀).mp htrace, ?_, hF, hdiff, hrep⟩
    intro v hv
    have h := hweak (jets v) (compatible_sectionJets c hc horient hpTop v) ((hzero v).mpr hv)
    simp only [weakCurrent, fluxVector_eq, dotProduct_fluxVector, SobolevChartFamily.metricFluxIntegral] at h ⊢
    exact h
  · intro k hk
    obtain ⟨R, hR⟩ := PLaplaceGenus.RelativelyCompactSurfaceChart.exists_surfaceBoundaryTrace_rightInverseL
      c₀ hc horient hp hpTop hcover
    let v := R k
    have hv : T v = k := hR k
    have hs := (isSmoothTrace_iff c hc horient hcover hp hpTop v).mpr (by
      change T v ∈ _
      rw [hv]
      exact hk)
    obtain ⟨d, h₁, h₂⟩ := hresponse (jets v) (compatible_sectionJets c hc horient hpTop v) hs
    change Tendsto (secondQuotient c g₁ (fun _ ↦ 1) ρ (jets f₀) (jets v)) _ _ at h₁
    change Tendsto (secondQuotient c g₂ (fun _ ↦ 1) ρ (jets f₀) (jets v)) _ _ at h₂
    rw [secondQuotient_eq c hc horient hcover hp hpTop g₁ (fun _ ↦ 1) ρ hρ f₀ v, hv] at h₁
    rw [secondQuotient_eq c hc horient hcover hp hpTop g₂ (fun _ ↦ 1) ρ hρ f₀ v, hv] at h₂
    exact ⟨d, h₁, h₂⟩

end PLaplaceGenus.MathlibOnly
