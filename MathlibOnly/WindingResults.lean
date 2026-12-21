import MathlibOnly.Winding
import MathlibOnly.ResponseEquivalence
import MathlibOnly.SurfaceTopologyEquivalence
import SurfaceBulkProperties
import Proof.Glue.G17Complete

noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology PLaplaceGenus.MathlibOnly

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

-- Use Mathlib’s manifold instances in the public declaration type.
attribute [-instance] IsManifold.one_of_two IsManifold.two_of_three
  IsManifold.three_of_infty in
theorem theorem_1_7
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => ((c i).chart.extend (𝓡∂ 2)) (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t) :
    Theorem17 c hc horient hcover root hroot hbd hp hpTop g σ hσ hσpos ρ hρ
      γ hγ hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos := by
  let c₀ := fun i ↦ (c i).toReleased
  let V := ReleasedSections c hc horient hpTop
  let T := PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient hp hpTop
  let jets := sectionJets c hc horient hpTop
  let g₀ := SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric
  let E := surfaceReducedEnergy hp hpTop c₀ hc horient g₀ σ ρ hρ
  let B := surfaceBulk hpTop c₀ hc horient g₀ σ ρ hρ
  let Smooth : (M → ℝ) → Prop := fun F ↦ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
  let integral (K : M → ℝ) (J : κ → ℝ → ℝ) :=
    ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * J k t * dens k t
  let current (F : M → ℝ) (J : κ → ℝ → ℝ) :=
    (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
    ∃ zF : LocalJets c p, CompatibleJets c zF ∧ Represents c zF F ∧
      ∀ (K : M → ℝ) (zK : LocalJets c p), Smooth K → CompatibleJets c zK → Represents c zK K →
      deriv (fun s : ℝ ↦ reducedEnergy c g σ ρ (zF + s • zK)) 0 = integral K J
  let current₀ (F : M → ℝ) (J : κ → ℝ → ℝ) :=
    (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
    ∃ zF : V, Represents c (jets zF) F ∧ ∀ (K : M → ℝ) (zK : V), Smooth K →
      Represents c (jets zK) K → fderiv ℝ E (T zF) (T zK) = integral K J
  let compatible := compatible_sectionJets c hc horient hpTop
  let toSection := toReleasedSections c hc horient hpTop
  have hcurrent (F : M → ℝ) (J : κ → ℝ → ℝ) : current F J = current₀ F J := by
    apply propext
    constructor
    · rintro ⟨hcont, hper, zF, hcF, hrF, htest⟩
      let f := toSection ⟨zF, hcF⟩
      refine ⟨hcont, hper, f, hrF, fun K zK hK hk ↦ ?_⟩
      exact (energy_line_deriv_eq c hc horient hcover hp hpTop g σ ρ hρ root hroot
        hσ.continuous hσpos f zK).symm.trans (htest K _ hK (compatible zK) hk)
    · rintro ⟨hcont, hper, zF, hrF, htest⟩
      refine ⟨hcont, hper, jets zF, compatible zF, hrF, fun K zK hK hk hrep ↦ ?_⟩
      let k := toSection ⟨zK, hk⟩
      exact (energy_line_deriv_eq c hc horient hcover hp hpTop g σ ρ hρ root hroot
        hσ.continuous hσpos zF k).trans (htest K k hK hrep)
  let regular (F : M → ℝ) :=
    ∃ (zF u : LocalJets c p) (U : M → ℝ),
      CompatibleJets c zF ∧ CompatibleJets c u ∧ Represents c zF F ∧ SameTrace c u zF ∧
      (∀ w : LocalJets c p, CompatibleJets c w → SameTrace c w zF →
        bulkEnergy c g σ ρ u ≤ bulkEnergy c g σ ρ w) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x ≠ 0) ∧
      Represents c u U
  let regular₀ (F : M → ℝ) :=
    ∃ (zF u : V) (U : M → ℝ), Represents c (jets zF) F ∧ T u = T zF ∧
      (∀ w : V, T w = T zF → B u ≤ B w) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x ≠ 0) ∧
      Represents c (jets u) U
  have hregular (F : M → ℝ) : regular F = regular₀ F := by
    apply propext
    let hmin := minimizes_iff c hc horient hcover hp hpTop (bulkEnergy c g σ ρ) B (fun _ ↦ rfl)
    let htrace := sameTrace_iff c hc horient hcover hp hpTop
    constructor
    · rintro ⟨zF, u, U, hz, hu, hr, ht, hm, hU, hn, hrU⟩
      let z₀ := toSection ⟨zF, hz⟩
      let u₀ := toSection ⟨u, hu⟩
      exact ⟨z₀, u₀, U, hr, (htrace u₀ z₀).mp ht, (hmin z₀ u₀).mp hm, hU, hn, hrU⟩
    · rintro ⟨zF, u, U, hr, ht, hm, hU, hn, hrU⟩
      exact ⟨jets zF, jets u, U, compatible zF, compatible u, hr,
        (htrace u zF).mpr ht, (hmin zF u).mpr hm, hU, hn, hrU⟩
  obtain ⟨hCW₀, hcurrent₀, hmax₀, hbound₀, hdefined₀, he₀, hgenus₀⟩ :=
    PLaplaceGenus.Glue.genusFromBoundaryWinding c₀ hc horient hcover root hroot hbd hp hpTop g σ hσ hσpos ρ hρ
      γ hγ hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos
  let hCW := (finiteCWType_iff M).mpr hCW₀
  letI : FiniteCWType M := hCW
  letI : TauCeti.FiniteCWType M := hCW₀
  letI : LocallyConnectedSpace ((𝓡∂ 2).boundary M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary M)
  unfold Theorem17
  use hCW
  dsimp only
  rw [eulerCharacteristic_eq M]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    change ∃! J, current F J
    simp only [hcurrent]
    exact hcurrent₀ F hF
  · obtain ⟨F, J, θ, hF, hJ, hD, hθ, hW⟩ := hmax₀
    exact ⟨F, J, θ, hF, Eq.mpr (hcurrent F J) hJ, hD, hθ, hW⟩
  · intro F J θ hF hJ hD hθ
    have ⟨hw, he⟩ := hbound₀ F J θ hF (Eq.mp (hcurrent F J) hJ) hD hθ
    exact ⟨hw, he.trans ⟨Eq.mpr (hregular F), Eq.mp (hregular F)⟩⟩
  · intro F J hF hJ hu
    exact hdefined₀ F J hF (Eq.mp (hcurrent F J) hJ) (Eq.mp (hregular F) hu)
  · with_unfolding_all exact he₀
  · intro e he hinj hd hj
    rw [cappedGenus_eq (⟨Subtype.val, continuous_subtype_val⟩ :
      C((𝓡∂ 2).boundary M, M)) e]
    with_unfolding_all exact hgenus₀ e he hinj hd hj

end PLaplaceGenus.MathlibOnly
