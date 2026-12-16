import WolffH2ChartPullback
import WolffAffineWkpUndilation

noncomputable section

set_option maxHeartbeats 5700000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Simultaneous dilation of both charts reduces a scale-dependent
coordinate change to the unit-scale pullback bound. The first
derivative remains bounded and only the scaled second derivative is
needed. The constant is fixed before either chart or wavelength. -/
theorem exists_scaledH2_chart_pullback {L c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U V : Opens E} {h : ℝ}, 0 < h →
      ∀ (Φ : E → E), ContDiff ℝ ∞ Φ →
      InjOn Φ U → MapsTo Φ U V →
      (∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L) →
      (∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|) →
      (∀ i j : Fin 2, ∀ x ∈ U, let a (y : E) := (fderiv ℝ Φ y (e j)) i
        |a x| ≤ M ∧ h * ‖∇ a x‖ ≤ M) →
      ∀ u : AffineSobolevSpace V 2, ∃ v : AffineSobolevSpace U 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
          (Wkp.value 2 u : E → ℝ) ∘ Φ ∧
        semiclassicalWkpNormSq h 2 v ≤ C * semiclassicalWkpNormSq h 2 u := by
  refine ⟨H2ChartPullbackBound L c M,by unfold H2ChartPullbackBound; positivity,?_⟩
  intro U V h hh Φ hΦ hinj hmaps hL hdet hcoef u
  let T := affineDilation (0 : E) h
  let S := affineUndilation (0 : E) h
  let U' : Opens E := ⟨T ⁻¹' U, U.isOpen.preimage (contDiff_affineDilation 0 h).continuous⟩
  let V' : Opens E := ⟨T ⁻¹' V, V.isOpen.preimage (contDiff_affineDilation 0 h).continuous⟩
  have hST : LeftInverse S T := affineUndilation_leftInverse 0 hh.ne'
  have hTS : RightInverse S T := affineUndilation_rightInverse 0 hh.ne'
  have hImg {W : Set E} : T '' (T ⁻¹' W) = W := by
    rw [image_preimage_eq_inter_range, hTS.surjective.range_eq, inter_univ]
  have hU : T '' (U' : Set E) = (U : Set E) := hImg
  have hV : T '' (V' : Set E) = (V : Set E) := hImg
  let Ψ := S ∘ Φ ∘ T
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (contDiff_affineUndilation 0 h).comp (hΦ.comp (contDiff_affineDilation 0 h))
  have hΨmaps : MapsTo Ψ U' V' := by
    intro x hx
    change T (S (Φ (T x))) ∈ V
    rw [hTS]
    exact hmaps hx
  have hΨinj : InjOn Ψ U' := by
    intro x hx y hy he
    exact hST.injective (hinj hx hy (hTS.injective he))
  have hD (x : E) : fderiv ℝ Ψ x = fderiv ℝ Φ (T x) := by
    let _ : Invertible (h⁻¹) := invertibleOfNonzero (inv_ne_zero hh.ne')
    have hEq : Ψ = (h⁻¹ : ℝ) • (Φ ∘ affineDilation 0 h) := by
      funext y
      simp [Ψ,S,T,affineUndilation]
    rw [hEq,fderiv_const_smul_of_invertible, fderiv_comp_affineDilation, smul_smul,
      inv_mul_cancel₀ hh.ne', one_smul]
  have hΨcoef (i j : Fin 2) (x : E) (hx : x ∈ U') :
      let a (y : E) := (fderiv ℝ Ψ y (e j)) i
      |a x| ≤ M ∧ ‖∇ a x‖ ≤ M := by
    let a (y : E) := (fderiv ℝ Φ y (e j)) i
    have ha : (fun y => (fderiv ℝ Ψ y (e j)) i) = a ∘ T :=
      funext fun y => congrArg (fun D : E →L[ℝ] E => D (e j) i) (hD y)
    rw [ha]
    have hGrad : ∇ (a ∘ T) x = h • ∇ a (T x) := by
      unfold gradient
      rw [fderiv_comp_affineDilation, map_smul]
    change |a (T x)| ≤ M ∧ ‖∇ (a ∘ T) x‖ ≤ M
    rw [hGrad,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact hcoef i j (T x) hx
  obtain ⟨u',hu'⟩ := exists_affineWkpRead 0 h hh.ne' hV 2 u
  obtain ⟨v',hv',hv'N⟩ := (exists_H2_chart_pullback_with_bound Ψ hΨ hΨinj hΨmaps hc hM
    (fun x hx => hD x ▸ hL (T x) hx) (fun x hx => hD x ▸ hdet (T x) hx)
    hΨcoef).2 1 zero_le_one le_rfl u'
  obtain ⟨v,hv,_,hvN⟩ := exists_affineUndilationWkp_semiclassicalNormSq 0 h hh hU 2 v'
  refine ⟨v, ?_, ?_⟩
  · have hdiff : DifferentiableOn ℝ Ψ (U' : Set E) := (hΨ.differentiable (by simp)).differentiableOn
    have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E)
      U'.isOpen hdiff hΨinj hΨmaps hc (fun x hx => hD x ▸ hdet (T x) hx)
    have hURead := ae_comp_of_map_absolutelyContinuous hΨ.continuous.aemeasurable
      (Measure.absolutelyContinuous_of_le_smul hmap) (hu'.value)
    have hSImg : affineDilation (0 : E) h⁻¹ '' (U : Set E) = (U' : Set E) := by
      have hS : affineDilation (0 : E) h⁻¹ = S := by ext x; simp [affineDilation,S,affineUndilation]
      rw [hS]
      refine Set.Subset.antisymm ?_ (fun x hx => ⟨T x,hx,hST x⟩)
      rintro _ ⟨x,hx,rfl⟩
      change T (S x) ∈ U
      rw [hTS]
      exact hx
    have hEq := affineDilation_eventuallyEq_comp 0 h⁻¹ (inv_ne_zero hh.ne') hSImg (hv'.trans hURead)
    have hRead := hv.value
    filter_upwards [hEq,hRead] with x hx hvx
    have hS : affineDilation (0 : E) h⁻¹ x = S x := by simp [affineDilation,S,affineUndilation]
    change Wkp.value 2 v x = Wkp.value 2 u (Φ x)
    rw [hvx]
    change Wkp.value 2 v' (affineDilation (0 : E) h⁻¹ x) =
      Wkp.value 2 u (T (S (Φ (T (affineDilation (0 : E) h⁻¹ x))))) at hx
    rwa [hS,hTS,hTS] at hx
  · rw [hvN,← hu'.semiclassicalNormSq 0 h hh hV,← mul_left_comm]
    have h := hv'N
    rw [semiclassicalWkpNormSq_one,semiclassicalWkpNormSq_one] at h
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaledH2_chart_pullback
