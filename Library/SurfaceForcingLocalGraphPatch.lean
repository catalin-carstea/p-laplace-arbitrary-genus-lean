import SurfaceForcingCutoffRead
import WolffLocalForcingPatch
import WolffChartGraphRead

noncomputable section

set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (κ : M → E) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)

local notation "ν" D => (Measure.restrict (surfaceDevelopingAreaMeasure c κ ρ) D)

include hc in
/-- Localize one smooth physical partition term using the chart read of
the compatible forcing, preserving its physical value on the source part
of the patch. -/
theorem surfaceDeveloping_exists_localGraphForcingPatch
    {D₁ : Set M} {Ω : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 (ν D₁) →L[ℝ] ChartValue (Ω i)}
    (j : ι) (hJ : ∀ u, (J j u : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω j)]
      (u : M → ℝ) ∘ (c j).coordinates.symm)
    {B : Opens E} {KB : Set E} (hKB : IsCompact KB) (hBK : (B : Set E) ⊆ KB)
    (hBd : (B : Set E) ⊆ (c j).domain) (hPlace : ForcingPatchPlacement B (Ω j) KB)
    {τ : M → ℝ} (hτ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ τ) (hτc : HasCompactSupport τ)
    (hτplace : tsupport τ ⊆ (c j).coordinates.symm '' (B : Set E)) :
    ∃ (C : ℝ) (K₀ : Set E) (P : ChartSobolevGraph Ω 2 J →L[ℝ] AffineSobolevSpace B 2),
      0 ≤ C ∧ IsCompact K₀ ∧ K₀ ⊆ B ∧
      (∀ f : ChartSobolevGraph Ω 2 J,
        (Wkp.value 2 (P f) : E → ℝ) =ᵐ[(volume : Measure E).restrict (B ⊓ Ω j)]
          (fun q => τ ((c j).coordinates.symm q) * f.val.1 ((c j).coordinates.symm q))) ∧
      (∀ f, ∀ᵐ q ∂(volume : Measure E).restrict B, q ∉ K₀ → Wkp.value 2 (P f) q = 0) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ f,
        semiclassicalWkpNormSq h 2 (P f) ≤ C * chartSobolevGraphNormSq h f := by
  obtain ⟨χ, hχ, hχc, hχB, hEq⟩ :=
    exists_surfaceForcing_chart_cutoff c hc j B.isOpen hBd hτ hτc hτplace
  have hPatch := exists_local_forcingPatch hKB hBK hPlace hχ hχc hχB
  refine Exists.elim hPatch (fun C hC => ?_)
  rcases hC with ⟨K₀, L, hC, hK₀, hK₀B, hValue, hSupp, hNorm⟩
  let P := L.comp (chartSobolevGraphReadL (J := J) (k := 2) j)
  refine ⟨C, K₀, P, hC, hK₀, hK₀B, ?_, fun f => hSupp (chartSobolevGraphReadL (J := J) (k := 2) j f), ?_⟩
  · intro f
    let u := chartSobolevGraphReadL (J := J) (k := 2) j f
    have hRead : (Wkp.value 2 u : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω j)]
        (f.val.1 : M → ℝ) ∘ (c j).coordinates.symm := by
      rw [chartSobolevGraphReadL_value]
      exact hJ f.val.1
    have hm := ae_mono (Measure.restrict_mono_set (volume : Measure E)
      (show (B ⊓ Ω j : Opens E) ≤ Ω j from inf_le_right))
    filter_upwards [hValue u, hRead.filter_mono hm, ae_restrict_mem (B ⊓ Ω j).isOpen.measurableSet]
      with q hq hqRead hqB
    change Wkp.value 2 (L u) q = _
    change Wkp.value 2 (L u) q = χ q * Wkp.value 2 u q at hq
    change Wkp.value 2 u q = f.val.1 ((c j).coordinates.symm q) at hqRead
    rw [hq, hqRead, hEq (show q ∈ B from hqB.1)]
    rfl
  · intro h hh h₁ f
    exact (hNorm h hh h₁ (chartSobolevGraphReadL (J := J) (k := 2) j f)).trans
      (mul_le_mul_of_nonneg_left (chartSobolevGraphReadL_semiclassical_le h j f) hC)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_exists_localGraphForcingPatch
