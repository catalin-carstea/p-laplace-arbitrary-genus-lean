import SurfaceDevelopingRegularDomainExtension
import WolffReferenceDevelopingWindows
import WolffReferenceChartMeasureRead
import WolffForcingExtensionAreaConjugation

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {e : ι → OpenPartialHomeomorph M E} {D G : Set M}
    (W : ReferenceDevelopingWindows c e D G)

local notation "μ[" k "]" => surfaceDevelopingAreaMeasure c k ρ
local notation "L₂[" k "," O "]" => Lp ℝ 2 (Measure.restrict μ[k] O)

omit [T2Space M] [Fintype ι] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
private theorem reference_forcingΩ_subset_domain (i : ι) :
    (W.Ω i : Set E) ⊆ (c i).domain :=
  subset_closure.trans ((W.buffers i).2.2.1.trans
    (interior_subset.trans ((W.buffers i).2.2.2.1.trans
      ((W.buffers i).2.2.2.2.1.trans (W.buffers i).2.2.2.2.2.1))))

omit [T2Space M] [Fintype ι] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
private theorem reference_forcingV_subset_domain (i : ι) :
    (W.V i : Set E) ⊆ (c i).domain :=
  (W.buffers i).2.2.2.2.1.trans (W.buffers i).2.2.2.2.2.1

omit [T2Space M] [Fintype ι] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
private theorem reference_forcingV_inverse_image (i : ι) :
    (c i).coordinates.symm '' (W.V i : Set E) ⊆ G :=
  (image_mono (W.buffers i).2.2.2.2.1).trans (W.buffers i).2.2.2.2.2.2

include hc ho hρ in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 215000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two fixed windows read the same physical representative for the
actual developing area of any smooth developing immersion. -/
theorem exists_referenceForcingChartReads
    (k : M → E) (hk : ContMDiff I IE ∞ k)
    (hImm : ∀ x, Injective (mfderiv I IE k x)) :
    ∃ (J : ∀ i, L₂[k, D] →L[ℝ] ChartValue (W.Ω i))
      (J' : ∀ i, L₂[k, G] →L[ℝ] ChartValue (W.V i)),
      (∀ i u, (J i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.Ω i)]
        (u : M → ℝ) ∘ (c i).coordinates.symm) ∧
      (∀ i u, (J' i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.V i)]
        (u : M → ℝ) ∘ (c i).coordinates.symm) := by
  classical
  choose m hm hmFloor using exists_surfaceDevelopingAreaDensity_floor c hc k hk hImm
  have hRead (i : ι) {O : Set M} (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (c i).domain)
      (hΩO : (c i).coordinates.symm '' (Ω : Set E) ⊆ O) :
      ∃ J : L₂[k, O] →L[ℝ] ChartValue Ω,
        ∀ u, (J u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
          (u : M → ℝ) ∘ (c i).coordinates.symm := by
    obtain ⟨J, _, hJ⟩ := exists_surfaceDeveloping_chartReadL2 c hc ho k hk hImm ρ hρ i
      Ω.isOpen.measurableSet hΩ hΩO (hm i)
      (fun q hq => hmFloor i q ((c i).domain_subset_coordinateClosure (hc i) (hΩ hq)))
    exact ⟨J, hJ⟩
  choose J hJ using fun i => hRead i (W.Ω i) (reference_forcingΩ_subset_domain c W i) (W.Ω_image i)
  choose J' hJ' using fun i => hRead i (W.V i) (reference_forcingV_subset_domain c W i)
    (reference_forcingV_inverse_image c W i)
  exact ⟨J, J', hJ, hJ'⟩

variable [SigmaCompactSpace M]

include hc ho hρ in
set_option maxHeartbeats 7500000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- One extension on the fixed reference windows works after changing to
any actual developing area with the same two domination constants. The
caller may supply any exact reference chart reads for that area. -/
theorem exists_referenceForcingExtension_of_exact_reads
    (hD : IsOpen D) (hG : IsOpen G) (hCompact : IsCompact (closure D)) (hDG : closure D ⊆ G)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (Φ : M → E), ContMDiff I IE ∞ Φ → (∀ x, Injective (mfderiv I IE Φ x)) →
      (μ[Φ] ≤ ENNReal.ofReal C₁ • μ[κ]) → (μ[κ] ≤ ENNReal.ofReal C₂ • μ[Φ]) →
      ∀ (K : ∀ i, L₂[Φ, D] →L[ℝ] ChartValue (W.Ω i)) (K' : ∀ i, L₂[Φ, G] →L[ℝ] ChartValue (W.V i)),
      (∀ i u, (K i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.Ω i)]
        (u : M → ℝ) ∘ (c i).coordinates.symm) →
      (∀ i u, (K' i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.V i)]
        (u : M → ℝ) ∘ (c i).coordinates.symm) →
      ∃ Ext : ChartSobolevGraph W.Ω 2 K →L[ℝ] ChartSobolevGraph W.V 2 K',
      (∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set (μ[Φ])
        (subset_closure.trans hDG)) (Ext f).val.1 = f.val.1) ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ f,
        Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤
          B * Real.sqrt (chartSobolevGraphNormSq h f) := by
  obtain ⟨J, J', hJ, hJ'⟩ := exists_referenceForcingChartReads c hc ho ρ hρ W κ hκ hImm
  obtain ⟨A, Ext, hA, hExt, hNorm⟩ := surfaceDeveloping_exists_forcingExtension_of_regular_domain
    c hc ho κ hκ hImm ρ hρ hD hG hCompact hDG W.Ω W.V W.A W.A_domain W.Ω_def W.regular
    W.K₁ (fun i => (W.buffers i).2.1) (fun i => (W.buffers i).2.2.2.2.1)
    (fun i => (W.buffers i).2.2.2.2.2.1) (reference_forcingV_inverse_image c W) J hJ J' hJ'
  have hIn : D ⊆ G := subset_closure.trans hDG
  obtain ⟨B, hB, hconj⟩ := exists_forcingExtension_conjugate_measure hIn
    W.Ω W.V J J' Ext hExt hA hC₁ hC₂ hNorm
  refine ⟨B, hB, fun Φ hΦ hΦImm hΦκ hκΦ K K' hK hK' => ?_⟩
  have hpre (i : ι) (f : L₂[Φ, D]) :
      J i (lpMeasureDominationRestrictL hC₂ hκΦ D f) = K i f :=
    referenceChart_read_domination_compatible c hc ho κ hκ hImm ρ hρ i
      (reference_forcingΩ_subset_domain c W i) (W.Ω_image i) (μ[Φ]) hC₂ hκΦ
      (J i) (K i) (hJ i) (hK i) f
  have hpost (i : ι) (f : L₂[κ, G]) :
      K' i (lpMeasureDominationRestrictL hC₁ hΦκ G f) = J' i f :=
    referenceChart_read_domination_compatible c hc ho Φ hΦ hΦImm ρ hρ i
      (reference_forcingV_subset_domain c W i) (reference_forcingV_inverse_image c W i)
      (μ[κ]) hC₁ hΦκ (K' i) (J' i) (hK' i) (hJ' i) f
  obtain ⟨Ext', hRestrict, _, hNorm'⟩ := hconj (μ[Φ]) hΦκ hκΦ K K' hpre hpost
  exact ⟨Ext', hRestrict, hNorm'⟩

include hc ho hρ in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- Choose the actual developing-area L² reads on both reference windows
and a forcing extension for every immersion in the family. A single
extension bound works for the entire parameter set and all scales in
the semiclassical interval. -/
theorem exists_referenceForcingExtension_family
    (hD : IsOpen D) (hG : IsOpen G) (hCompact : IsCompact (closure D)) (hDG : closure D ⊆ G)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (s : Set ℝ) (Φ : ℝ → M → E)
    (hΦ : ∀ h ∈ s, ContMDiff I IE ∞ (Φ h))
    (hΦImm : ∀ h ∈ s, ∀ x, Injective (mfderiv I IE (Φ h) x))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦκ : ∀ h ∈ s, μ[(Φ h)] ≤ ENNReal.ofReal C₁ • μ[κ])
    (hκΦ : ∀ h ∈ s, μ[κ] ≤ ENNReal.ofReal C₂ • μ[(Φ h)]) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ h ∈ s,
      ∃ (K : ∀ i, L₂[(Φ h), D] →L[ℝ] ChartValue (W.Ω i))
        (K' : ∀ i, L₂[(Φ h), G] →L[ℝ] ChartValue (W.V i))
        (Ext : ChartSobolevGraph W.Ω 2 K →L[ℝ] ChartSobolevGraph W.V 2 K'),
        (∀ i u, (K i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.Ω i)]
          (u : M → ℝ) ∘ (c i).coordinates.symm) ∧
        (∀ i u, (K' i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.V i)]
          (u : M → ℝ) ∘ (c i).coordinates.symm) ∧
        (∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set (μ[(Φ h)])
          (subset_closure.trans hDG)) (Ext f).val.1 = f.val.1) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ f,
          Real.sqrt (chartSobolevGraphNormSq t (Ext f)) ≤
            B * Real.sqrt (chartSobolevGraphNormSq t f) := by
  obtain ⟨B, hB, hExt⟩ := exists_referenceForcingExtension_of_exact_reads c hc ho ρ hρ W
    hD hG hCompact hDG κ hκ hImm hC₁ hC₂
  refine ⟨B, hB, fun h hh => ?_⟩
  obtain ⟨K, K', hK, hK'⟩ :=
    exists_referenceForcingChartReads c hc ho ρ hρ W (Φ h) (hΦ h hh) (hΦImm h hh)
  obtain ⟨Ext, hrestrict, hbound⟩ :=
    hExt (Φ h) (hΦ h hh) (hΦImm h hh) (hΦκ h hh) (hκΦ h hh) K K' hK hK'
  exact ⟨K, K', Ext, hK, hK', hrestrict, hbound⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_referenceForcingChartReads
#print axioms PLaplaceGenus.Wolff.exists_referenceForcingExtension_of_exact_reads
#print axioms PLaplaceGenus.Wolff.exists_referenceForcingExtension_family
