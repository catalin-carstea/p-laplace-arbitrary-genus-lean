import SurfaceCoverFluxTransport
import SurfaceBoundaryRegularitySupplement

noncomputable section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

section
variable {M ι κ : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] [Fintype κ]

private noncomputable def supplementPartition (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    SmoothPartitionOfUnity (ι ⊕ κ) (𝓡∂ 2) M univ := by
  let f : ι ⊕ κ → C^∞⟮𝓡∂ 2, M; 𝓘(ℝ), ℝ⟯ := Sum.elim ρ (fun _ => ⟨fun _ => 0, contMDiff_const⟩)
  have hsum (x : M) : ∑ᶠ i, f i x = 1 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    change (∑ i, ρ i x) + (∑ _ : κ, (0 : ℝ)) = 1
    rw [Finset.sum_const_zero, add_zero]
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  exact {
    toFun := f
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := fun i x => Sum.rec (fun j => ρ.nonneg j x) (fun _ => le_rfl) i
    sum_eq_one' := fun x _ => hsum x
    sum_le_one' := fun x => (hsum x).le }

end

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype ι] [Fintype κ]
    (c : ι ⊕ κ → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "d" => (fun i => c (Sum.inl i))
local notation "hd" => (fun i => hc (Sum.inl i))
local notation "ho" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hpTop
local notation "V₀" => SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily d hd ho) hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "T₀" => surfaceBoundaryTraceL d hd ho hp hpTop

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compatible extension of a weak section satisfies the same weak
equation on the augmented atlas. The original partition is extended by
zero and the original metric is the restriction of the augmented metric. -/
theorem exists_supplementPartition_preservesWeak
    (hcover : (⋃ i, (d i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (d i).source))
    (u : V₀) (v : V) (hv : ∀ i, v.1 (Sum.inl i) = u.1 i)
    (hweak : let part := surfaceWeightedPartition d hd ho (g.restrict Sum.inl) σ ρ hρ
      ∀ w : V₀, T₀ w = 0 →
        (toSobolevChartFamily d hd ho).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) :
    ∃ (ρ' : SmoothPartitionOfUnity (ι ⊕ κ) (𝓡∂ 2) M univ)
      (hρ' : ρ'.IsSubordinate (fun i => (c i).source)),
      let part := surfaceWeightedPartition c hc horient g σ ρ' hρ'
      (∀ i x, ρ' (Sum.inl i) x = ρ i x) ∧ (∀ j x, ρ' (Sum.inr j) x = 0) ∧
      ∀ w : V, T w = 0 →
        (toSobolevChartFamily c hc horient).metricFluxIntegral part.metric part.weighted v.1 w.1 = 0 := by
  let ρ' : SmoothPartitionOfUnity (ι ⊕ κ) (𝓡∂ 2) M univ := supplementPartition ρ
  have hρ' : ρ'.IsSubordinate (fun i => (c i).source) := by
    intro i
    cases i with
    | inl i => exact hρ i
    | inr j =>
      change tsupport (fun _ : M => (0 : ℝ)) ⊆ _
      simp [tsupport]
  obtain ⟨E, D, hE, hD⟩ := exists_atlasSubcoverTraceEquiv c hc horient Sum.inl hp hpTop hcover
  refine ⟨ρ', hρ', fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro w hw
  have hw₀ : T₀ (E w) = 0 := by rw [← hD, hw, map_zero]
  have hold := hweak (E w) hw₀
  unfold SobolevChartFamily.metricFluxIntegral at hold ⊢
  rw [Fintype.sum_sum_type]
  have hρL (i : ι) (x : M) : ρ' (.inl i) x = ρ i x := rfl
  have hρR (j : κ) (x : M) : ρ' (.inr j) x = 0 := rfl
  simpa only [surfaceWeightedPartition, SurfaceMetricInCharts.restrict,
    SobolevChartFamily.chartMeasure, RelativelyCompactSurfaceChart.toSobolevChartFamily, hρL, hρR, hv, ← hE w, zero_mul, integral_zero,
    Finset.sum_const_zero, add_zero] using hold

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_supplementPartition_preservesWeak
