import WeakDerivativeCompactChain
import RadialGradientSmoothness

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped NNReal ENNReal Topology ContDiff

noncomputable section

namespace PLaplaceGenus

/-- For an actual natural gradient with a continuous nonvanishing
representative, the ordinary gradient has an L² weak derivative on a
relatively compact noncritical patch, with the exact inverse-radial
first jet. No differentiability of the ordinary gradient is assumed. -/
theorem hasWeakFDerivOn_raw_gradient_offCritical
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U Ω : Opens E} {K : Set E} (hK : IsCompact K) (hUK : (U : Set E) ⊆ K) (hKΩ : K ⊆ Ω)
    {s : ℝ} (hs : -1 < s) {a : E → E} {D : E → E →L[ℝ] E}
    (ha : ContinuousOn a Ω) (ha₀ : ∀ x ∈ K, a x ≠ 0)
    (h : HasWeakFDerivOn μ Ω (radialGradientPower s ∘ a) D)
    (hD : MemLp D 2 (μ.restrict (Ω : Set E))) :
    let b := (s + 1)⁻¹ - 1
    let G := fun x => (fderiv ℝ (radialGradientPower b) (radialGradientPower s (a x))).comp (D x)
    HasWeakFDerivOn μ U a G ∧ MemLp G 2 (μ.restrict (U : Set E)) := by
  intro b G
  let N := radialGradientPower s ∘ a
  let L := N '' K
  have hN : ContinuousOn N Ω := (continuous_radialGradientPower hs).comp_continuousOn ha
  have hL : IsCompact L := hK.image_of_continuousOn (hN.mono hKΩ)
  have hL₀ : L ⊆ ({0}ᶜ : Set E) := by
    rintro y ⟨x, hx, rfl⟩
    change ‖a x‖ ^ s • a x ≠ 0
    exact smul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr (ha₀ x hx)) s).ne' (ha₀ x hx)
  have hUΩ : U ≤ Ω := hUK.trans hKΩ
  have hM : AEStronglyMeasurable N (μ.restrict (U : Set E)) :=
    (hN.mono hUΩ).aestronglyMeasurable U.isOpen.measurableSet
  have hR : ∀ᵐ x ∂μ.restrict (U : Set E), N x ∈ L :=
    (ae_restrict_mem (μ := μ) U.isOpen.measurableSet).mono fun x hx => ⟨x, hUK hx, rfl⟩
  have hg := hasWeakFDerivOn_comp_of_contDiffOn_compact_range (h.mono hUΩ) hM
    (hD.mono_measure (Measure.restrict_mono_set μ hUΩ)) hL isOpen_compl_singleton hL₀ hR
    (contDiffOn_radialGradientPower_ne_zero (n := 1) b)
  exact ⟨hg.1.congr_ae (Eventually.of_forall (fun x => radialGradientPower_inverse hs (a x))), hg.2⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_raw_gradient_offCritical
