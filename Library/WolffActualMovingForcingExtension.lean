import WolffActualReferenceMovingTransitions
import WolffReferenceGraphPullback
import WolffMovingReferenceForcingExtension
import WolffNestedInverseSheetLpRead

noncomputable section

open Function Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "H" => EuclideanHalfSpace 2
local notation "IE" => 𝓘(ℝ, E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {e : ι → OpenPartialHomeomorph M E} {D G : Set M}
    (Q : ReferenceDevelopingWindows c e D G)

local notation "μ[" k "]" => surfaceDevelopingAreaMeasure c k ρ
local notation "L₂[" k "," O "]" => Lp ℝ 2 (Measure.restrict μ[k] O)

variable [SigmaCompactSpace M]

include hc ho hρ in
set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- Produce the pre- and post-transfer operators from the actual smooth
scaled coordinate changes, while accepting any exact reads on the
specified moving sheets. The resulting extended physical field restricts
to the original field and has a uniform semiclassical H² graph bound. -/
theorem exists_actualMovingForcingExtension_of_reads
    (hD : IsOpen D) (hG : IsOpen G) (hCompact : IsCompact (closure D)) (hDG : closure D ⊆ G)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    (Φ : ℝ → M → E) (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    {ε A B d Mdet C₁ C₂ : ℝ} (hε : ε ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (hMdet : 0 < Mdet) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hΦImm : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hΦκ : ∀ h ∈ Ioc (0 : ℝ) ε, μ[Φ h] ≤ ENNReal.ofReal C₁ • μ[κ])
    (hκΦ : ∀ h ∈ Ioc (0 : ℝ) ε, μ[κ] ≤ ENNReal.ofReal C₂ • μ[Φ h])
    (hRead : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ (F h i : E → E))
    (hInv : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hFjet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ q ∈ Q.Vdev i,
      d ≤ (fderiv ℝ (F h i : E → E) q).det ∧
      ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ B ∧
      h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ B)
    (hIjet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ q ∈ modulatedDevelopingWindow (F h i) (Q.Vdev i),
      Mdet⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) q).det| ∧
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) q‖ ≤ A ∧
      h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) q‖ ≤ A) :
    let Ω (h : ℝ) i := modulatedDevelopingWindow (F h i) (Q.Ωdev i)
    let U (h : ℝ) i := modulatedDevelopingWindow (F h i) (Q.Vdev i)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) ε,
      ∀ (J : ∀ i, L₂[Φ h, D] →L[ℝ] ChartValue (Ω h i))
        (J' : ∀ i, L₂[Φ h, G] →L[ℝ] ChartValue (U h i)),
      (∀ i f, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
        (f : M → ℝ) ∘ (g h i).symm) →
      (∀ i f, (J' i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (U h i)]
        (f : M → ℝ) ∘ (g h i).symm) →
      ∃ Ext : ChartSobolevGraph (Ω h) 2 J →L[ℝ] ChartSobolevGraph (U h) 2 J', ∀ f,
        lpMeasureRestrictionL (Measure.restrict_mono_set μ[Φ h]
          (subset_closure.trans hDG)) (Ext f).val.1 = f.val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤
          C * Real.sqrt (chartSobolevGraphNormSq h f) := by
  intro Ω U
  obtain ⟨b, r, L, m, hL, hm, hFixed⟩ :=
    exists_fixed_referenceDevelopingTransitions c hc κ hκ hImm e he hSrc Q
  obtain ⟨Cpre, hCpre, hPre⟩ := exists_referenceGraph_pullback (M := M) (ι := ι)
    (L := B * L) (C := B * L + B * L ^ 2) (mul_pos hd hm) (by positivity)
  obtain ⟨Cpost, hCpost, hPost⟩ := exists_referenceGraph_pullback (M := M) (ι := ι)
    (L := L * A) (C := L * A + L * A ^ 2) (mul_pos hm (inv_pos.mpr hMdet))
    (by positivity)
  obtain ⟨Cext, hCext, hExt⟩ := exists_movingReferenceForcingExtension c hc ho ρ hρ Q
    hD hG hCompact hDG κ hκ hImm (Ioc (0 : ℝ) ε) Φ hΦ hΦImm
    (A := Cpre) hC₁ hC₂ (zero_le_one.trans hCpost) hΦκ hκΦ
  refine ⟨Cpost * Cext * Cpre, by positivity, ?_⟩
  intro h hh J J' hJ hJ'
  have h₁ : h ≤ 1 := hh.2.trans hε
  obtain ⟨K, K', hK, hK'⟩ :=
    exists_referenceForcingChartReads c hc ho ρ hρ Q (Φ h) (hΦ h hh) (hΦImm h hh)
  have hTrans (i : ι) (O : Opens E) (hO : (O : Set E) ⊆ Q.V i) :=
    actualReferenceMovingTransition_of_bounds Q i (F h i) (g h i) (hRead h hh i)
      (b i) (r i) (hFixed i).1 (hFixed i).2.1 (hFixed i).2.2.1 (hFixed i).2.2.2.1
      O hO hh.1 h₁ hL hB hm.le hMdet.le (hFixed i).2.2.2.2.1 (hFixed i).2.2.2.2.2
      (hF h hh i) (hInv h hh i)
      (fun q hq => ⟨(hFjet h hh i q hq).1.trans (le_abs_self _), (hFjet h hh i q hq).2⟩)
      (hIjet h hh i)
  have hTΩ (i : ι) :
      ScaledH2CoordinateChange h (B * L) (d * m) (B * L + B * L^2)
        (Q.Ω i) (Ω h i) (F h i ∘ b i) ∧
      EqOn (c i).coordinates.symm ((g h i).symm ∘ (F h i ∘ b i)) (Q.Ω i) := by
    have hsub : (Q.Ω i : Set E) ⊆ Q.V i := subset_closure.trans
      ((Q.buffers i).2.2.1.trans (interior_subset.trans (Q.buffers i).2.2.2.1))
    have hdata := hTrans i (Q.Ω i) hsub
    change ScaledH2CoordinateChange h (B * L) (d * m) (B * L + B * L^2)
      (Q.Ω i) (F h i '' (Q.Ωdev i : Set E)) (F h i ∘ b i) ∧ _
    rw [Q.Ωdev_eq i]
    exact ⟨hdata.1, hdata.2.2.1⟩
  have hTV (i : ι) :
      ScaledH2CoordinateChange h (L * A) (m * Mdet⁻¹) (L * A + L * A^2)
        (U h i) (Q.V i) (r i ∘ (F h i).symm) ∧
      EqOn (g h i).symm ((c i).coordinates.symm ∘ (r i ∘ (F h i).symm)) (U h i) := by
    have hdata := hTrans i (Q.V i) Subset.rfl
    change ScaledH2CoordinateChange h (L * A) (m * Mdet⁻¹) (L * A + L * A^2)
      (F h i '' (Q.Vdev i : Set E)) (Q.V i) (r i ∘ (F h i).symm) ∧
      EqOn (g h i).symm ((c i).coordinates.symm ∘ (r i ∘ (F h i).symm))
        (F h i '' (Q.Vdev i : Set E))
    rw [Q.Vdev_eq i]
    exact ⟨hdata.2.1, hdata.2.2.2⟩
  obtain ⟨pre, hpre⟩ := hPre (Measure.restrict μ[Φ h] D) hh.1
    (fun i => F h i ∘ b i) (fun i => (c i).coordinates.symm) (fun i => (g h i).symm)
    (fun i => (hTΩ i).1) (fun i => (hTΩ i).2)
    J K hJ hK
  obtain ⟨post, hpost⟩ := hPost (Measure.restrict μ[Φ h] G) hh.1
    (fun i => r i ∘ (F h i).symm) (fun i => (g h i).symm) (fun i => (c i).coordinates.symm)
    (fun i => (hTV i).1) (fun i => (hTV i).2)
    K' J' hK' hJ'
  exact hExt h hh hh.1.le h₁ (Ω h) (U h) J J' K K' hK hK' pre post hpre hpost

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_actualMovingForcingExtension_of_reads
