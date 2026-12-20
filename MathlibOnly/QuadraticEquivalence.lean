import MathlibOnly.QuadraticResponse
import MathlibOnly.SurfaceTraceEquivalence
import SurfaceIntrinsicMetric
import MetricSupport.Reconstruction

noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Filter Matrix MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "c₀" => (fun i ↦ RelativelyCompactSurfaceChart.toReleased (c i))
local notation "A" => releasedAtlas c hc horient
local notation "V" => ReleasedSections (p := p) c hc horient hpTop
local notation "T" => PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient hp hpTop
local notation "V₂" => ReleasedSections (p := 2) c hc horient ENNReal.ofNat_ne_top
local notation "T₂" => PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient
  (p := 2) (by norm_num) ENNReal.ofNat_ne_top
local notation "jets" => sectionJets (p := p) c hc horient hpTop
local notation "jets₂" => sectionJets (p := 2) c hc horient ENNReal.ofNat_ne_top

include hcover in
private theorem exists_sameTrace_iff (k : V) (P : LocalJets c p → Prop) :
    (∃ v : LocalJets c p, CompatibleJets c v ∧ SameTrace c v (jets k) ∧ P v) ↔
      ∃ v : V, T v = T k ∧ P (jets v) := by
  constructor
  · rintro ⟨v, hv, ht, hP⟩
    let w := toReleasedSections c hc horient hpTop ⟨v, hv⟩
    exact ⟨w, (sameTrace_iff c hc horient hcover hp hpTop w k).mp ht, hP⟩
  · rintro ⟨v, ht, hP⟩
    exact ⟨jets v, compatible_sectionJets c hc horient hpTop v,
      (sameTrace_iff c hc horient hcover hp hpTop v k).mpr ht, hP⟩

include hcover in
theorem quadraticInfimum_eq (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (c i).source)) (u k : V) (k₂ : V₂) :
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c₀ hc horient g₀ σ ρ hρ
    let a : ι → ChartPlane → Fin 2 → ℝ := fun i x => WithLp.ofLp (W1p.gradient (u.1 i) x)
    let density : ι → (Fin 2 → ℝ) → ChartPlane → ℝ := fun i b x =>
      part.weighted i x * (b ⬝ᵥ conductivity p.toReal (g₀.coeff i x) (a i x) *ᵥ b)
    quadraticInfimum c g σ ρ (jets u) (jets k) (jets₂ k₂) =
      if 2 < p then
        sInf {e | ∃ v : V, T v = T k ∧
          (∀ i, Integrable (fun x => density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x)
            ((A).chartMeasure i)) ∧
          e = ∑ i, ∫ x, density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x ∂(A).chartMeasure i}
      else
        sInf {e | ∃ v : V₂, T₂ v = T₂ k₂ ∧
          (∀ i, ∀ᵐ x ∂(A).chartMeasure i, a i x = 0 → W1p.gradient (v.1 i) x = 0) ∧
          (∀ i, Integrable (fun x => density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x)
            ((A).chartMeasure i)) ∧
          e = ∑ i, ∫ x, density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x ∂(A).chartMeasure i} := by
  dsimp only
  unfold quadraticInfimum
  dsimp only
  split_ifs
  · apply congrArg sInf
    ext e
    exact exists_sameTrace_iff c hc horient hcover hp hpTop k _
  · apply congrArg sInf
    ext e
    exact exists_sameTrace_iff c hc horient hcover (p := 2) (by norm_num : (1 : ℝ≥0∞) < 2)
      ENNReal.ofNat_ne_top k₂ _

end PLaplaceGenus.MathlibOnly
