import WeakDerivativeAnisotropicChain
import NaturalizedFactoredFlux
import WeightedChartFluxFactor
import WeakChartDivergenceCurl
import Mathlib.Analysis.Normed.Operator.NormedSpace

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ENNReal Topology ContDiff Distributions InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
private abbrev M := E →L[ℝ] E

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rotation-neutral Euler flux of a chart is genuinely weakly
differentiable once the natural gradient has an L² weak derivative.
The weak derivative is the ordinary chain formula evaluated against
that L² weak derivative at almost every point. -/
theorem hasWeakFDerivOn_naturalized_weightedChartFlux
    {p : ℝ} (hp : 2 ≤ p) {Ω W : Opens E}
    {K : Set E} (hK : IsCompact K) (hΩK : (Ω : Set E) ⊆ K) (hKW : K ⊆ W)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    {a : E → E} {D : E → M}
    (h : HasWeakFDerivOn volume Ω (radialGradientPower ((p - 2) / 2) ∘ a) D)
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ a) 2 (volume.restrict (Ω : Set E)))
    (hD : MemLp D 2 (volume.restrict (Ω : Set E))) :
    HasWeakFDerivOn volume Ω (fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (a x))))
      (fun x => (fderiv ℝ (naturalizedFactoredFlux ((p - 2) / 2))
        (pChartFluxFactor (A x), radialGradientPower ((p - 2) / 2) (a x))).comp
        ((fderiv ℝ (pChartFluxFactor ∘ A) x).prod (D x))) := by
  let ν := volume.restrict (Ω : Set E)
  let s := (p - 2) / 2
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  let L := pChartFluxFactor ∘ A
  let L₀ := (Ω : Set E).indicator L
  let dL₀ := (Ω : Set E).indicator (fderiv ℝ L)
  let N := radialGradientPower s ∘ a
  have hL : ContDiffOn ℝ 1 L W := contDiffOn_pChartFluxFactor.comp hA fun x hx => by
    have hpA := hpos x hx
    exact ⟨hpA.diag_pos, hpA.det_pos⟩
  have hDL : ContinuousOn (fderiv ℝ L) W := hL.continuousOn_fderiv_of_isOpen W.isOpen le_rfl
  have hLocL : ContDiffOn ℝ 1 L Ω := hL.mono (hΩK.trans hKW)
  have hL₀ : L =ᵐ[ν] L₀ := by
    filter_upwards [ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with x hx
    exact (indicator_of_mem hx L).symm
  have hdL₀ : fderiv ℝ L =ᵐ[ν] dL₀ := by
    filter_upwards [ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with x hx
    exact (indicator_of_mem hx (fderiv ℝ L)).symm
  have hWL : HasWeakFDerivOn volume Ω L₀ dL₀ :=
    (hLocL.hasWeakFDerivOn_fderiv.congr_ae hL₀).congr_ae_deriv hdL₀
  have hLm : AEStronglyMeasurable L₀ ν :=
    ((hL.continuousOn.mono (hΩK.trans hKW)).aestronglyMeasurable
      Ω.isOpen.measurableSet).congr hL₀
  have hdLm : AEStronglyMeasurable dL₀ ν :=
    ((hDL.mono (hΩK.trans hKW)).aestronglyMeasurable Ω.isOpen.measurableSet).congr hdL₀
  let dnorm := fun x : E => ‖fderiv ℝ L x‖
  have hdnc : ContinuousOn dnorm K := by
    change ContinuousOn ((fun t : E →L[ℝ] M => ‖t‖) ∘ fderiv ℝ L) K
    exact (@continuous_norm (E →L[ℝ] M) _).comp_continuousOn (hDL.mono hKW)
  have hxDL : IsCompact (dnorm '' K) := hK.image_of_continuousOn hdnc
  obtain ⟨B, hB⟩ := hxDL.bddAbove
  let Cset : Set M := insert 0 (L '' K)
  have hCset : IsCompact Cset := (hK.image_of_continuousOn (hL.continuousOn.mono hKW)).insert 0
  obtain ⟨C, hC, hgrowth⟩ := exists_naturalizedFactoredFlux_growth_constants hs hCset
  have hdLB (x : E) : ‖dL₀ x‖ ≤ max 0 B := by
    by_cases hx : x ∈ (Ω : Set E)
    · dsimp only [dL₀]
      rw [indicator_of_mem hx]
      exact (hB ⟨x, hΩK hx, rfl⟩).trans (le_max_right _ _)
    · dsimp only [dL₀]
      rw [indicator_of_notMem hx, @norm_zero (E →L[ℝ] M) _]
      exact le_max_left _ _
  have hLC (x : E) : L₀ x ∈ Cset := by
    by_cases hx : x ∈ (Ω : Set E)
    · dsimp only [L₀]
      rw [indicator_of_mem hx]
      exact mem_insert_of_mem _ ⟨x, hΩK hx, rfl⟩
    · dsimp only [L₀]
      rw [indicator_of_notMem hx]
      exact mem_insert _ _
  have hchain := hasWeakFDerivOn_anisotropic_comp hWL hLm hdLm h hN hD
    (contDiff_one_naturalizedFactoredFlux hs) hC (le_max_left 0 B) hdLB
    (fun x => (hgrowth _ (hLC x) _).1)
    (fun w v ⟨x, hx⟩ => by rw [hx]; exact (hgrowth _ (hLC x) _).2 v)
  refine (hchain.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hL₀, ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with x hx hxΩ
    change naturalizedFactoredFlux s (L₀ x, radialGradientPower s (a x)) = _
    rw [← hx, naturalizedFactoredFlux_radialGradientPower (by linarith : -1 < s)]
    exact (congrArg (fun t => factoredGradientFlux t (L x) (a x)) (by dsimp only [s]; ring :
      2 * s = p - 2)).trans
      (factoredGradientFlux_pChartFluxFactor p (hpos x (hKW (hΩK hxΩ))) (a x))
  · filter_upwards [hL₀, hdL₀] with x hx hdx
    change (fderiv ℝ (naturalizedFactoredFlux s) (L₀ x, N x)).comp ((dL₀ x).prod (D x)) =
      (fderiv ℝ (naturalizedFactoredFlux s) (L x, N x)).comp ((fderiv ℝ L x).prod (D x))
    rw [← hx, ← hdx]

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_naturalized_weightedChartFlux
