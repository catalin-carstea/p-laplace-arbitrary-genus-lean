import MathlibOnly.LinearRecovery
import MathlibOnly.SurfaceTraceEquivalence
import SurfaceLinearBoundaryResponse
import SurfaceInverseUniquenessCaller
import SurfaceIntrinsicMetric

noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  {c : ι → RelativelyCompactSurfaceChart M}

local notation "c₀" => (fun i ↦ RelativelyCompactSurfaceChart.toReleased (c i))

def ConductivityDensity.toReleased (C : ConductivityDensity c) : SurfaceConductivityDensity c₀ where
  coeff := C.coeff
  continuousOn := C.continuousOn
  posDef := C.posDef
  change_coordinates := C.covariant

theorem ConductivityDensity.isSmooth_iff (C : ConductivityDensity c) :
    C.IsSmooth ↔ C.toReleased.IsSmooth c₀ := Iff.rfl

theorem ConductivityDensity.pullbackEq_iff (Φ : M → M) (C₁ C₂ : ConductivityDensity c) :
    C₁.PullbackEq Φ C₂ ↔ SurfaceConductivityDensity.PullbackEq c₀ Φ C₁.toReleased C₂.toReleased :=
  Iff.rfl

variable
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ z ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source z).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (root : ι) (hroot : (c root).center.val 0 = 0)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
private theorem twoGreater : (1 : ℝ≥0∞) < 2 := by norm_num

local notation "V" => ReleasedSections c hc horient twoFinite
local notation "X" => PLaplaceGenus.RelativelyCompactSurfaceChart.BoundaryTraceSpace (p := 2) c₀ hc
local notation "T" => PLaplaceGenus.RelativelyCompactSurfaceChart.surfaceBoundaryTraceL c₀ hc horient
  twoGreater twoFinite
local notation "jets" => sectionJets c hc horient twoFinite
local notation "lift" => toReleasedSections c hc horient twoFinite

theorem linearFlux_eq (C : ConductivityDensity c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : V) :
    linearFlux C ρ (jets u) (jets w) = surfaceDensityFlux (c := c₀) hc horient C.toReleased ρ u.1 w.1 :=
  rfl

include hcover in
private theorem sameTrace_zero_iff (u : V) : SameTrace c (jets u) 0 ↔ T u = 0 := by
  have h := sameTrace_iff c hc horient hcover twoGreater twoFinite u 0
  have hzero : jets (0 : V) = 0 := rfl
  rw [hzero, map_zero] at h
  exact h

include hcover root hroot in
private theorem sameWeakLinearDN_of_pairings (C₁ C₂ : ConductivityDensity c)
    (h : SameLinearBoundaryPairings C₁ C₂) :
    SameWeakLinearDN (c := c₀) hc horient C₁.toReleased C₂.toReleased := by
  obtain ⟨ρ, hρ, hpairs⟩ := h
  obtain ⟨R, hR⟩ := PLaplaceGenus.RelativelyCompactSurfaceChart.exists_surfaceBoundaryTrace_rightInverseL
    c₀ hc horient twoGreater twoFinite hcover
  let g : SurfaceMetricInCharts c₀ := (exists_surfaceMetricInCharts (c := c₀) hc).some
  obtain ⟨H₁, Λ₁, hH₁, hΛ₁, _, hunique₁⟩ :=
    exists_surfaceDensity_linearBoundaryResponse (c := c₀) hc horient C₁.toReleased g hcover root hroot ρ hρ
  obtain ⟨H₂, _, hH₂, _, _, hunique₂⟩ :=
    exists_surfaceDensity_linearBoundaryResponse (c := c₀) hc horient C₂.toReleased g hcover root hroot ρ hρ
  refine ⟨ρ, hρ, H₁, H₂, Λ₁, hH₁, hH₂, hΛ₁, ?_⟩
  intro f w
  let hcompat := compatible_sectionJets c hc horient twoFinite
  obtain ⟨J₁, J₂, hJ₁, hJ₂, htr₁, htr₂, hw₁, hw₂, hpair⟩ := hpairs (jets (R f)) (hcompat _)
  let u₁ : V := lift ⟨J₁, hJ₁⟩
  let u₂ : V := lift ⟨J₂, hJ₂⟩
  have hu₁ : u₁ = H₁ f := hunique₁ f u₁
    (((sameTrace_iff c hc horient hcover twoGreater twoFinite u₁ (R f)).mp htr₁).trans (hR f))
    (fun z hz ↦ (linearFlux_eq (c := c) hc horient C₁ ρ u₁ z).symm.trans (hw₁ _ (hcompat z) ((sameTrace_zero_iff (c := c) hc horient hcover z).mpr hz)))
  have hu₂ : u₂ = H₂ f := hunique₂ f u₂
    (((sameTrace_iff c hc horient hcover twoGreater twoFinite u₂ (R f)).mp htr₂).trans (hR f))
    (fun z hz ↦ (linearFlux_eq (c := c) hc horient C₂ ρ u₂ z).symm.trans (hw₂ _ (hcompat z) ((sameTrace_zero_iff (c := c) hc horient hcover z).mpr hz)))
  calc
    Λ₁ f (T w) = surfaceDensityFlux (c := c₀) hc horient C₁.toReleased ρ u₁.1 w.1 := by rw [hu₁]; exact hΛ₁ f w
    _ = linearFlux C₁ ρ (jets u₁) (jets w) := (linearFlux_eq (c := c) hc horient C₁ ρ u₁ w).symm
    _ = linearFlux C₂ ρ (jets u₂) (jets w) := hpair _ (hcompat w)
    _ = surfaceDensityFlux (c := c₀) hc horient C₂.toReleased ρ (H₂ f).1 w.1 :=
      (linearFlux_eq (c := c) hc horient C₂ ρ u₂ w).trans (congrArg (fun u : V ↦
        surfaceDensityFlux (c := c₀) hc horient C₂.toReleased ρ u.1 w.1) hu₂)

include hcover in
private theorem pairings_of_sameWeakLinearDN (C₁ C₂ : ConductivityDensity c)
    (h : SameWeakLinearDN (c := c₀) hc horient C₁.toReleased C₂.toReleased) :
    SameLinearBoundaryPairings C₁ C₂ := by
  obtain ⟨ρ, hρ, H₁, H₂, Λ, hH₁, hH₂, hΛ₁, hΛ₂⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  intro J hJ
  let f := lift ⟨J, hJ⟩
  let hcompat := compatible_sectionJets c hc horient twoFinite
  let u₁ : V := H₁ (T f)
  let u₂ : V := H₂ (T f)
  have ht₁ := (sameTrace_iff c hc horient hcover twoGreater twoFinite u₁ f).mpr (hH₁ (T f))
  have ht₂ := (sameTrace_iff c hc horient hcover twoGreater twoFinite u₂ f).mpr (hH₂ (T f))
  refine ⟨jets u₁, jets u₂, hcompat u₁, hcompat u₂, ht₁, ht₂, ?_, ?_, ?_⟩
  · intro Z hZ hz
    let z : V := lift ⟨Z, hZ⟩
    have htz : T z = 0 := (sameTrace_zero_iff (c := c) hc horient hcover z).mp hz
    exact (linearFlux_eq (c := c) hc horient C₁ ρ (H₁ (T f)) z).trans
      ((hΛ₁ (T f) z).symm.trans (by rw [htz, map_zero]))
  · intro Z hZ hz
    let z : V := lift ⟨Z, hZ⟩
    have htz : T z = 0 := (sameTrace_zero_iff (c := c) hc horient hcover z).mp hz
    exact (linearFlux_eq (c := c) hc horient C₂ ρ (H₂ (T f)) z).trans
      ((hΛ₂ (T f) z).symm.trans (by rw [htz, map_zero]))
  · intro Z hZ
    let z : V := lift ⟨Z, hZ⟩
    exact (linearFlux_eq (c := c) hc horient C₁ ρ (H₁ (T f)) z).trans
      ((hΛ₁ (T f) z).symm.trans
        ((hΛ₂ (T f) z).trans (linearFlux_eq (c := c) hc horient C₂ ρ (H₂ (T f)) z).symm))

include hcover root hroot in
theorem sameLinearBoundaryPairings_iff (C₁ C₂ : ConductivityDensity c) :
    SameLinearBoundaryPairings C₁ C₂ ↔ SameWeakLinearDN (c := c₀) hc horient C₁.toReleased C₂.toReleased :=
  ⟨sameWeakLinearDN_of_pairings hc horient hcover root hroot C₁ C₂,
    pairings_of_sameWeakLinearDN hc horient hcover C₁ C₂⟩

end PLaplaceGenus.MathlibOnly
