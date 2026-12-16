import WolffReferenceForcingExtensionFamily
import WolffMovingForcingExtension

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

variable [SigmaCompactSpace M]

include hc ho hρ in
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fixed-reference forcing extension in moving windows, conditional only
on the two physical-value-preserving chart transfers and their uniform
semiclassical bounds. The full bound is uniform before the chart and
scale parameter is chosen. -/
theorem exists_movingReferenceForcingExtension
    (hD : IsOpen D) (hG : IsOpen G) (hCompact : IsCompact (closure D)) (hDG : closure D ⊆ G)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (s : Set ℝ) (Φ : ℝ → M → E)
    (hΦ : ∀ h ∈ s, ContMDiff I IE ∞ (Φ h))
    (hΦImm : ∀ h ∈ s, ∀ x, Injective (mfderiv I IE (Φ h) x))
    {C₁ C₂ A C : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C)
    (hΦκ : ∀ h ∈ s, μ[(Φ h)] ≤ ENNReal.ofReal C₁ • μ[κ])
    (hκΦ : ∀ h ∈ s, μ[κ] ≤ ENNReal.ofReal C₂ • μ[(Φ h)]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ s, 0 ≤ h → h ≤ 1 →
      ∀ (Ω' V' : ι → Opens E)
        (J : ∀ i, L₂[(Φ h), D] →L[ℝ] ChartValue (Ω' i))
        (J' : ∀ i, L₂[(Φ h), G] →L[ℝ] ChartValue (V' i))
        (K : ∀ i, L₂[(Φ h), D] →L[ℝ] ChartValue (W.Ω i))
        (K' : ∀ i, L₂[(Φ h), G] →L[ℝ] ChartValue (W.V i)),
      (∀ i u, (K i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.Ω i)]
        (u : M → ℝ) ∘ (c i).coordinates.symm) →
      (∀ i u, (K' i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (W.V i)]
        (u : M → ℝ) ∘ (c i).coordinates.symm) →
      ∀ (pre : ChartSobolevGraph Ω' 2 J →L[ℝ] ChartSobolevGraph W.Ω 2 K)
        (post : ChartSobolevGraph W.V 2 K' →L[ℝ] ChartSobolevGraph V' 2 J'),
      (∀ f, (pre f).val.1 = f.val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (pre f)) ≤ A * Real.sqrt (chartSobolevGraphNormSq h f)) →
      (∀ f, (post f).val.1 = f.val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (post f)) ≤ C * Real.sqrt (chartSobolevGraphNormSq h f)) →
      ∃ Ext : ChartSobolevGraph Ω' 2 J →L[ℝ] ChartSobolevGraph V' 2 J', ∀ f,
        lpMeasureRestrictionL (Measure.restrict_mono_set (μ[(Φ h)])
          (subset_closure.trans hDG)) (Ext f).val.1 = f.val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤
          C * B * A * Real.sqrt (chartSobolevGraphNormSq h f) := by
  obtain ⟨B, hB, hExt⟩ := exists_referenceForcingExtension_of_exact_reads c hc ho ρ hρ W
    hD hG hCompact hDG κ hκ hImm hC₁ hC₂
  refine ⟨B, hB, ?_⟩
  intro h hs hh h₁ Ω' V' J J' K K' hK hK' pre post hpre hpost
  obtain ⟨ext, hrestrict, hbound⟩ :=
    hExt (Φ h) (hΦ h hs) (hΦImm h hs) (hΦκ h hs) (hκΦ h hs) K K' hK hK'
  exact exists_movingForcingExtension
    (lpMeasureRestrictionL (Measure.restrict_mono_set (μ[(Φ h)]) (subset_closure.trans hDG))) h
    pre ext post hB hC hpre (fun f => ⟨hrestrict f, hbound h hh h₁ f⟩) hpost

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_movingReferenceForcingExtension
