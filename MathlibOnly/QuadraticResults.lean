import MathlibOnly.QuadraticEquivalence
import MathlibOnly.ResponseEquivalence
import Proof.Glue.Form122

noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Filter Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

theorem theorem_12_2
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty) (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g : SurfaceMetric M) (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (c i).source))
    (F : M → ℝ) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (z u : LocalJets c p)
    (hz : CompatibleJets c z ∧ Represents c z F) (hu : CompatibleJets c u ∧ SameTrace c u z)
    (humin : ∀ w : LocalJets c p, CompatibleJets c w → SameTrace c w z →
      bulkEnergy c g σ ρ u ≤ bulkEnergy c g σ ρ w)
    (Γ : Set M) (hΓbd : Γ ⊆ (𝓡∂ 2).boundary M) (hΓne : Γ.Nonempty)
    (hΓopen : IsOpen (Subtype.val ⁻¹' Γ : Set ((𝓡∂ 2).boundary M)))
    (W : Set M) (hW : IsOpen W) (hΓW : Γ ⊆ W) (δ : ℝ) (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ᵐ x ∂volume.restrict ((c i).domain : Set SurfacePlane),
      ((c i).chart.extend (𝓡∂ 2)).symm x ∈ W →
        let a := WithLp.ofLp (jetGradient (u i) x)
        δ ^ 2 ≤ a ⬝ᵥ (chartMetric g (c i) x)⁻¹ *ᵥ a)
    (K : M → ℝ) (hK : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ K) (hKW : tsupport K ⊆ W)
    (hKΓ : tsupport (fun y : (𝓡∂ 2).boundary M ↦ K y) ⊆ Subtype.val ⁻¹' Γ)
    (zK : LocalJets c p) (hzK : CompatibleJets c zK ∧ Represents c zK K)
    (zK₂ : LocalJets c 2) (hzK₂ : CompatibleJets c zK₂ ∧ Represents c zK₂ K) :
    Theorem122 c hc horient hcover root hroot hbd hp hpTop hp₂ g σ hσ hσpos ρ hρ
      F hF z u hz hu humin Γ hΓbd hΓne hΓopen W hW hΓW δ hδ hcollar
      K hK hKW hKΓ zK hzK zK₂ hzK₂ := by
  let c₀ := fun i ↦ (c i).toReleased
  let z₀ := toReleasedSections c hc horient hpTop ⟨z, hz.1⟩
  let u₀ := toReleasedSections c hc horient hpTop ⟨u, hu.1⟩
  let k₀ := toReleasedSections c hc horient hpTop ⟨zK, hzK.1⟩
  let k₂ := toReleasedSections c hc horient ENNReal.ofNat_ne_top ⟨zK₂, hzK₂.1⟩
  let g₀ := SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric
  let T := PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient hp hpTop
  let E := surfaceReducedEnergy hp hpTop c₀ hc horient g₀ σ ρ hρ
  let B := surfaceBulk hpTop c₀ hc horient g₀ σ ρ hρ
  have ht := (sameTrace_iff c hc horient hcover hp hpTop u₀ z₀).mp hu.2
  have hm := (minimizes_iff c hc horient hcover hp hpTop (bulkEnergy c g σ ρ) B
    (fun _ ↦ rfl) z₀ u₀).mp humin
  have h := PLaplaceGenus.Glue.secondResponseFromQuadraticInfimum c₀ hc horient hcover root hroot hbd hp hpTop hp₂
    g σ hσ hσpos ρ hρ F hF z₀ u₀ hz.2 ht hm Γ hΓbd hΓne hΓopen W hW hΓW δ hδ hcollar
    K hK hKW hKΓ k₀ hzK.2 k₂ hzK₂.2
  have hQ := quadraticInfimum_eq c hc horient hcover hp hpTop g σ ρ hρ u₀ k₀ k₂
  change quadraticInfimum c g σ ρ u zK zK₂ = _ at hQ
  have e₀ := reducedEnergy_eq c hc horient hcover hp hpTop g σ ρ hρ z₀
  have ht' := energy_line_eq c hc horient hcover hp hpTop g σ ρ hρ z₀ k₀
  have hs := energy_line_deriv_eq c hc horient hcover hp hpTop g σ ρ hρ root hroot hσ.continuous hσpos z₀ k₀
  have hSymm := secondQuotient_eq c hc horient hcover hp hpTop g σ ρ hρ z₀ k₀
  change reducedEnergy c g σ ρ z = E (T z₀) at e₀
  change ∀ t : ℝ, reducedEnergy c g σ ρ (z + t • zK) = E (T z₀ + t • T k₀) at ht'
  change deriv (fun t : ℝ ↦ reducedEnergy c g σ ρ (z + t • zK)) 0 = fderiv ℝ E (T z₀) (T k₀) at hs
  change secondQuotient c g σ ρ z zK = symmetricSecondQuotient E (T z₀) (T k₀) at hSymm
  unfold Theorem122
  dsimp only
  rw [hs, hSymm]
  simp only [hQ, e₀, ht']
  exact h

end PLaplaceGenus.MathlibOnly
