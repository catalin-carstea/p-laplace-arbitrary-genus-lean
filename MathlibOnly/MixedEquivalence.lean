import MathlibOnly.MixedRecovery
import MathlibOnly.SurfaceEnergyEquivalence
import SurfaceMixedRecovery

noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ z ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source z).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (hp : 1 < p) (hpTop : p ≠ ⊤) (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "c₀" => (fun i ↦ RelativelyCompactSurfaceChart.toReleased (c i))
local notation "A" => releasedAtlas c hc horient
local notation "Vq" => ReleasedSections (p := q) c hc horient hqTop
local notation "Tq" => PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient hq hqTop
local notation "jets" => sectionJets (p := q) c hc horient hqTop

include hcover in
theorem mixedReducedEnergy_eq (g : SurfaceMetric M) (α σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i ↦ (c i).source)) (u : Vq) :
    mixedReducedEnergy c p g α σ ρ (jets u) =
      surfaceMixedReducedEnergy hpTop hq hqTop hpq c₀ hc horient
        (SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric)
        (mixedWeight α σ p.toReal) (mixedWeight α σ q.toReal) ρ hρ (Tq u) := by
  let g₀ := SurfaceMetricInCharts.ofIntrinsic c₀ hc g.toContinuousRiemannianMetric
  letI : ∀ i, IsFiniteMeasure (volume.restrict ((A).domain i : Set ChartPlane)) :=
    fun i ↦ SobolevChartFamily.isFiniteMeasure_restrict_chart ((c₀ i).bounded_domain)
  let J := (A).compatibleExponent hpTop hqTop hpq
  let B (v : Vq) := surfaceBulk hqTop c₀ hc horient g₀ (mixedWeight α σ q.toReal) ρ hρ v +
    surfaceBulk hpTop c₀ hc horient g₀ (mixedWeight α σ p.toReal) ρ hρ (J v)
  let C (v : LocalJets c q) := bulkEnergy c g (mixedWeight α σ q.toReal) ρ v +
    mixedTerm c g (mixedWeight α σ p.toReal) ρ p.toReal v
  change sInf (C '' {v | CompatibleJets c v ∧ SameTrace c v (jets u)}) =
    sInf (B '' {v | Tq v = Tq u})
  have hCB (v : Vq) : C (jets v) = B v := by
    have hq' : bulkEnergy c g (mixedWeight α σ q.toReal) ρ (jets v) =
        surfaceBulk hqTop c₀ hc horient g₀ (mixedWeight α σ q.toReal) ρ hρ v := rfl
    unfold C B
    rw [hq']
    congr 1
  apply congrArg sInf
  ext e
  constructor
  · rintro ⟨v, ⟨hv, ht⟩, rfl⟩
    let w := toReleasedSections c hc horient hqTop ⟨v, hv⟩
    exact ⟨w, (sameTrace_iff c hc horient hcover hq hqTop w u).mp ht, (hCB w).symm⟩
  · rintro ⟨v, ht, rfl⟩
    exact ⟨jets v, ⟨compatible_sectionJets c hc horient hqTop v,
      (sameTrace_iff c hc horient hcover hq hqTop v u).mpr ht⟩, hCB v⟩

include hcover hp in
theorem sameMixedEnergy_iff (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₁ g₂ : SurfaceMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₂ : Continuous α₂) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    (∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
      (_ : ρ.IsSubordinate (fun i ↦ (c i).source)) (K : LocalJets c q),
      CompatibleJets c K →
        mixedReducedEnergy c p g₁ α₁ σ₁ ρ K = mixedReducedEnergy c p g₂ α₂ σ₂ ρ K) ↔
    (∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
      (hρ : ρ.IsSubordinate (fun i ↦ (c i).source)),
      fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hpq c₀ hc horient
          (SurfaceMetricInCharts.ofIntrinsic c₀ hc g₁.toContinuousRiemannianMetric)
          (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) =
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hpq c₀ hc horient
          (SurfaceMetricInCharts.ofIntrinsic c₀ hc g₂.toContinuousRiemannianMetric)
          (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ)) := by
  let g₁' := SurfaceMetricInCharts.ofIntrinsic c₀ hc g₁.toContinuousRiemannianMetric
  let g₂' := SurfaceMetricInCharts.ofIntrinsic c₀ hc g₂.toContinuousRiemannianMetric
  have hcont (α σ : M → ℝ) (ha : Continuous α) (hs : Continuous σ) (s : ℝ) :
      Continuous (mixedWeight α σ s) := by
    by_cases h : s = 2 <;> simp [mixedWeight, h, ha, hs]
  have hpos (α σ : M → ℝ) (ha : ∀ x, 0 < α x) (hs : ∀ x, 0 < σ x) (s : ℝ) :
      ∀ x, 0 < mixedWeight α σ s x := by
    by_cases h : s = 2
    · simpa [mixedWeight, h] using ha
    · simpa [mixedWeight, h] using hs
  constructor
  · intro h ρ hρ
    apply congrArg (fderiv ℝ)
    funext x
    obtain ⟨R, hR⟩ := PLaplaceGenus.RelativelyCompactSurfaceChart.exists_surfaceBoundaryTrace_rightInverseL
      c₀ hc horient hq hqTop hcover
    obtain ⟨u, rfl⟩ := hR.surjective x
    rw [← mixedReducedEnergy_eq c hc horient hcover hpTop hq hqTop hpq g₁ α₁ σ₁ ρ hρ u,
      ← mixedReducedEnergy_eq c hc horient hcover hpTop hq hqTop hpq g₂ α₂ σ₂ ρ hρ u]
    exact h ρ hρ _ (compatible_sectionJets c hc horient hqTop u)
  · intro h ρ hρ K hK
    let u := toReleasedSections c hc horient hqTop ⟨K, hK⟩
    have h₁ := surfaceMixedReducedEnergy_eq_radial_integral hp hpTop hq hqTop hpq c₀ hc horient
      hcover root hroot g₁' (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal)
      (hcont α₁ σ₁ hα₁ hσ₁ _) (hcont α₁ σ₁ hα₁ hσ₁ _) (hpos α₁ σ₁ hα₁pos hσ₁pos _)
      (hpos α₁ σ₁ hα₁pos hσ₁pos _) ρ hρ (Tq u)
    have h₂ := surfaceMixedReducedEnergy_eq_radial_integral hp hpTop hq hqTop hpq c₀ hc horient
      hcover root hroot g₂' (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal)
      (hcont α₂ σ₂ hα₂ hσ₂ _) (hcont α₂ σ₂ hα₂ hσ₂ _) (hpos α₂ σ₂ hα₂pos hσ₂pos _)
      (hpos α₂ σ₂ hα₂pos hσ₂pos _) ρ hρ (Tq u)
    change mixedReducedEnergy c p g₁ α₁ σ₁ ρ (jets u) = mixedReducedEnergy c p g₂ α₂ σ₂ ρ (jets u)
    rw [mixedReducedEnergy_eq c hc horient hcover hpTop hq hqTop hpq g₁ α₁ σ₁ ρ hρ u,
      mixedReducedEnergy_eq c hc horient hcover hpTop hq hqTop hpq g₂ α₂ σ₂ ρ hρ u, h₁, h₂, h ρ hρ]

end PLaplaceGenus.MathlibOnly
