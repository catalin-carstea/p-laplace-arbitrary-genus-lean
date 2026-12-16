import SurfaceDevelopingForcingExtension
import SurfaceForcingPatchOverlap
import SurfaceForcingPatchPartition
import SurfaceForcingPartition

noncomputable section

set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι α : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [Fintype α]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "ν" D => (Measure.restrict (surfaceDevelopingAreaMeasure c κ ρ) D)

include hc horient hκ hImm hρ in
/-- Compact chart placements and the local forcing patch formulas
produce a single extension in the actual adapted-area graph. -/
theorem surfaceDeveloping_exists_forcingExtension_of_compact_patches
    {D₁ D S : Set M} (hD₁ : MeasurableSet D₁) (hD : D₁ ⊆ D) (hS : D₁ ⊆ S)
    (Ω U : ι → Opens E) (KU : ι → Set E)
    (hKU : ∀ i, IsCompact (KU i))
    (hUK : ∀ i, (U i : Set E) ⊆ KU i) (hKc : ∀ i, KU i ⊆ (c i).domain)
    (hUD : ∀ i, (c i).coordinates.symm '' (U i : Set E) ⊆ D)
    (J : ∀ i, Lp ℝ 2 (ν D₁) →L[ℝ] ChartValue (Ω i))
    (J' : ∀ i, Lp ℝ 2 (ν D) →L[ℝ] ChartValue (U i))
    (hJ' : ∀ i u, (J' i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)]
      (u : M → ℝ) ∘ (c i).coordinates.symm)
    (j : α → ι) (B B₁ : α → Opens E) (KB K₀ : α → Set E)
    (hKB : ∀ p, IsCompact (KB p)) (hK₀ : ∀ p, IsCompact (K₀ p))
    (hBK : ∀ p, (B p : Set E) ⊆ KB p) (hKd : ∀ p, KB p ⊆ (c (j p)).domain)
    (hK₀B : ∀ p, K₀ p ⊆ B p) (hB₁B : ∀ p, B₁ p ≤ B p)
    (hBD : ∀ p, (c (j p)).coordinates.symm '' (B p : Set E) ⊆ D)
    (hImage : ∀ p, (c (j p)).coordinates.symm '' (B₁ p : Set E) =
      (c (j p)).coordinates.symm '' (B p : Set E) ∩ D₁)
    (χ : SmoothPartitionOfUnity α (𝓡∂ 2) M S)
    (hχ : χ.IsSubordinate (fun p => (c (j p)).coordinates.symm '' (B p : Set E)))
    (P : ∀ p, ChartSobolevGraph Ω 2 J →L[ℝ] AffineSobolevSpace (B p) 2)
    (hPnorm : ∀ p, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ f,
      semiclassicalWkpNormSq h 2 (P p f) ≤ C₀ * chartSobolevGraphNormSq h f)
    (hP : ∀ p f, ∀ᵐ x ∂((volume : Measure E).restrict (B p)),
      x ∉ K₀ p → Wkp.value 2 (P p f) x = 0)
    (hPvalue : ∀ p f,
      (Wkp.value 2 (P p f) : E → ℝ) =ᵐ[(volume : Measure E).restrict (B₁ p)]
        (fun q => χ p ((c (j p)).coordinates.symm q) * f.val.1 ((c (j p)).coordinates.symm q))) :
    ∃ (C : ℝ) (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph U 2 J'),
      0 ≤ C ∧
      (∀ f, lpMeasureRestrictionL
        (Measure.restrict_mono_set (surfaceDevelopingAreaMeasure c κ ρ) hD) (Ext f).val.1 = f.val.1) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ f,
        Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤ C * Real.sqrt (chartSobolevGraphNormSq h f) := by
  classical
  have hU (i : ι) := (hUK i).trans (hKc i)
  have hB (p : α) := (hBK p).trans (hKd p)
  have hO (p : α) (i : ι) := surfaceDeveloping_exists_forcingPatch_overlap
    (c i) (c (j p)) (hc i) (hc (j p)) (horient i (j p)) (U i) (B p)
    (hKU i) (hKB p) (hK₀ p) (hUK i) (hBK p) (hKc i) (hKd p) (hK₀B p)
  choose V Φ K hVU hG hOverlap hΦ hK hKV hSupp using hO
  let G (p : α) (i : ι) := Classical.choice (hG p i)
  choose C₀ hC₀ hNorm using hPnorm
  have hPartition (f : ChartSobolevGraph Ω 2 J) :
      (fun x => ∑ p, ((c (j p)).coordinates.symm '' (B p : Set E)).indicator
        ((Wkp.value 2 (P p f) : E → ℝ) ∘ (c (j p)).coordinates) x) =ᵐ[ν D₁] f.val.1 := by
    apply ae_sum_forcing_eq_of_smoothPartition hD₁ hS χ
    intro p
    have hχzero (x : M) (hx : x ∉ (c (j p)).coordinates.symm '' (B p : Set E)) : χ p x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (hχ p hs))
    exact ae_surfaceForcing_write_eq_partition_mul c hc horient κ hκ hImm ρ hρ (j p)
      hD₁ (B₁ p).isOpen.measurableSet (hB p) (hB₁B p) (hImage p) hχzero (hPvalue p f)
  exact surfaceDeveloping_exists_forcingExtension_of_chart_patches c hc horient κ hκ hImm ρ hρ
    hD Ω U hU hUD J J' hJ' j B hB hBD P K₀ hP C₀ hC₀
    (fun h hh h₁ p f => hNorm p h hh h₁ f)
    V hVU Φ G hOverlap hΦ K hK hKV hSupp hPartition

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_exists_forcingExtension_of_compact_patches
