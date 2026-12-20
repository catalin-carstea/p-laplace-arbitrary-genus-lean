import MathlibOnly.SecondResponse
import MathlibOnly.SurfaceEnergyEquivalence
import SurfaceSmoothTraceDensity

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Function Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

private theorem deriv_along_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X → ℝ) (f k : X) (hE : HasFDerivAt E (fderiv ℝ E f) f) :
    deriv (fun t : ℝ ↦ E (f + t • k)) 0 = fderiv ℝ E f k := by
  have hline : HasDerivAt (fun t : ℝ ↦ f + t • k) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add f
  have hE' : HasFDerivAt E (fderiv ℝ E f) (f + (0 : ℝ) • k) := by
    simpa only [zero_smul, add_zero] using hE
  exact (hE'.comp_hasDerivAt (0 : ℝ) hline).deriv

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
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
local notation "jets" => sectionJets (p := p) c hc horient hpTop
local notation "toSection" => toReleasedSections (p := p) c hc horient hpTop

include hcover in
theorem isSmoothTrace_iff (u : V) :
    IsSmoothTrace c (jets u) ↔
      T u ∈ PLaplaceGenus.RelativelyCompactSurfaceChart.smoothSurfaceTraceSubmodule c₀ hc horient hpTop hp := by
  change _ ↔ ∃ v : V,
    PLaplaceGenus.RelativelyCompactSurfaceChart.IsSmoothSurfaceSection c₀ hc horient hpTop v ∧ T v = T u
  constructor
  · rintro ⟨K, hK, htrace, f, hf, hrep⟩
    let v := toSection ⟨K, hK⟩
    exact ⟨v, ⟨f, hf, hrep⟩, (sameTrace_iff c hc horient hcover hp hpTop v u).mp htrace⟩
  · rintro ⟨v, ⟨f, hf, hrep⟩, htrace⟩
    exact ⟨jets v, compatible_sectionJets c hc horient hpTop v,
      (sameTrace_iff c hc horient hcover hp hpTop v u).mpr htrace, f, hf, hrep⟩

include hcover in
theorem minimizes_iff (A : LocalJets c p → ℝ) (B : V → ℝ) (hAB : ∀ v : V, A (jets v) = B v)
    (z u : V) :
    (∀ w : LocalJets c p, CompatibleJets c w → SameTrace c w (jets z) → A (jets u) ≤ A w) ↔
    (∀ w : V, T w = T z → B u ≤ B w) := by
  constructor
  · intro hm w hw
    rw [← hAB u, ← hAB w]
    exact hm (jets w) (compatible_sectionJets c hc horient hpTop w)
      ((sameTrace_iff c hc horient hcover hp hpTop w z).mpr hw)
  · intro hm w hw ht
    let v := toSection ⟨w, hw⟩
    change A (jets u) ≤ A (jets v)
    rw [hAB u, hAB v]
    exact hm v ((sameTrace_iff c hc horient hcover hp hpTop v z).mp ht)

variable [ConnectedSpace M]
  (g : SurfaceMetric M) (σ : M → ℝ)
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i ↦ (c i).source))

local notation "E" => surfaceReducedEnergy hp hpTop c₀ hc horient
  (SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric) σ ρ hρ

include hcover in
theorem energy_line_eq (u v : V) (t : ℝ) :
    reducedEnergy c g σ ρ (jets u + t • jets v) = E (T u + t • T v) := by
  change reducedEnergy c g σ ρ (jets (u + t • v)) = _
  rw [reducedEnergy_eq c hc horient hcover hp hpTop g σ ρ hρ, map_add, map_smul]

include hcover in
theorem secondQuotient_eq (u v : V) :
    secondQuotient c g σ ρ (jets u) (jets v) = symmetricSecondQuotient E (T u) (T v) := by
  funext t
  unfold secondQuotient symmetricSecondQuotient
  rw [energy_line_eq c hc horient hcover hp hpTop g σ ρ hρ u v t,
    reducedEnergy_eq c hc horient hcover hp hpTop g σ ρ hρ]
  rw [show jets u - t • jets v = jets u + (-t) • jets v by rw [neg_smul, sub_eq_add_neg],
    energy_line_eq c hc horient hcover hp hpTop g σ ρ hρ u v (-t), neg_smul, sub_eq_add_neg]

include hcover in
theorem energy_line_deriv_eq (root : ι) (hroot : (c root).center.val 0 = 0)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) (u v : V) :
    deriv (fun t : ℝ ↦ reducedEnergy c g σ ρ (jets u + t • jets v)) 0 =
      fderiv ℝ E (T u) (T v) := by
  have hE := surfaceReducedEnergy_spec hp hpTop c₀ hc horient hcover root hroot
    (SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric) σ hσ hσpos ρ hρ
  obtain ⟨_, _, _, _, hdiff, _, _⟩ := hE
  rw [show (fun t : ℝ ↦ reducedEnergy c g σ ρ (jets u + t • jets v)) =
    (fun t : ℝ ↦ E (T u + t • T v)) from funext (energy_line_eq c hc horient hcover hp hpTop g σ ρ hρ u v)]
  exact deriv_along_line E (T u) (T v) (hdiff (T u)).hasFDerivAt

end PLaplaceGenus.MathlibOnly
