import MathlibOnly.FixedBoundaryData
import MathlibOnly.ResponseEquivalence
import Proof.Glue.FixedAssembly

noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Function Matrix Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

-- Use Mathlib’s manifold instances in the public declaration type.
attribute [-instance] IsManifold.one_of_two IsManifold.two_of_three
  IsManifold.three_of_infty in
theorem theorem_1_4
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (κ : M → SurfacePlane) (hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ)
    (hκimm : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) κ x))
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (hG₀ : G₀.PosDef) (a : Fin 2 → ℝ) (ha : a ≠ 0)
    (g₀ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (hg₀ : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x), g₀.inner x v w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x v) ⬝ᵥ
        G₀ *ᵥ WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x w))
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) {p₀ p₁ : ℝ} (hp₀ : 1 < p₀) (hp₀₁ : p₀ ≤ p₁) :
    Theorem14 c hc horient hcover root hroot hbd κ hκ hκimm G₀ hG₀ a ha g₀ hg₀ hα hα₁ hp₀ hp₀₁ := by
  let c₀ := fun i ↦ (c i).toReleased
  obtain ⟨ε, C, hε, hC, h⟩ := PLaplaceGenus.Glue.existsUniformFixedTraceBranch c₀ hc horient hcover root hroot
    hbd κ hκ hκimm G₀ hG₀ a ha g₀ hg₀ hα hα₁ hp₀ hp₀₁
  refine ⟨ε, C, hε, hC, ?_⟩
  intro p hpI g δ hδ ρ hρ
  let hp : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr (lt_of_lt_of_le hp₀ hpI.1)
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp.le⟩
  let pt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨z, u, U, hz, hu, hm, hU, hr, hn, hc₀⟩ := h p hpI g hδ ρ hρ
  let jets := sectionJets c hc horient pt
  let E := continuousMetricEnergy (p := ENNReal.ofReal p) c g.toContinuousRiemannianMetric ρ
  let B := surfaceBulk pt c₀ hc horient
    (SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric) (fun _ ↦ 1) ρ hρ
  have hEB (w : ReleasedSections c hc horient pt) : E (jets w) = B w := by
    unfold E B continuousMetricEnergy surfaceBulk
    simp only [surfaceWeightedPartition, mul_one] <;> rfl
  exact ⟨jets z, jets u, U, compatible_sectionJets c hc horient pt z,
    compatible_sectionJets c hc horient pt u, hz, (sameTrace_iff c hc horient hcover hp pt u z).mpr hu,
    (minimizes_iff c hc horient hcover hp pt E B hEB z u).mpr hm, hU, hr, hn, hc₀⟩

end PLaplaceGenus.MathlibOnly
