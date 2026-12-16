import ProductCoordinateDeriv
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Gradient
namespace PLaplaceGenus

/-- Every product-direction first derivative of a smooth representative of a
canonical half-space W²,² class has an integrable square. -/
theorem smooth_product_first_integrable
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
    (f : ReflectionPlane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hrep : Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] f)
    (d : ℝ × ℝ) :
    Integrable (fun z => directionalDeriv d (fun z => f (WithLp.toLp 2 z)) z ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hg := (smooth_halfSpace_fields_memLp u f hf hrep).2.1
  have hm := (innerSL ℝ (WithLp.toLp 2 d)).comp_memLp' hg
  have hi := halfSpace_product_integrable_sq _ hm
  convert hi using 1
  funext z
  rw [product_directional_eq_gradient f hf]
  exact congrArg (fun r : ℝ => r ^ 2) (real_inner_comm _ _)

/-- Every product-coordinate mixed second derivative of a smooth representative
of a canonical half-space W²,² class has an integrable square. -/
theorem smooth_product_second_integrable
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
    (f : ReflectionPlane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hrep : Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] f)
    (d e : ℝ × ℝ) :
    Integrable (fun z => directionalDeriv e (directionalDeriv d (fun z => f (WithLp.toLp 2 z))) z ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hH := (smooth_halfSpace_fields_memLp u f hf hrep).2.2
  have hHe := (ContinuousLinearMap.apply ℝ ReflectionPlane (WithLp.toLp 2 e)).comp_memLp' hH
  have hm := (innerSL ℝ (WithLp.toLp 2 d)).comp_memLp' hHe
  have hi := halfSpace_product_integrable_sq _ hm
  convert hi using 1
  funext z
  rw [product_second_directional_eq_hessian f hf]
  exact congrArg (fun r : ℝ => r ^ 2) (real_inner_comm _ _)

/-- Every half-space Sobolev class with a globally smooth representative has an
actual 3,-2 reflected W²,² graph whose restriction recovers that class. -/
theorem smooth_class_has_reflection_extension
    (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
    (f : ReflectionPlane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hrep : Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] f) :
    ∃ U : Wkp (volume : Measure ReflectionPlane) ⊤ 2 2,
      Wkp.value 2 U =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
        reflectedValue (fun z => f (WithLp.toLp 2 z)) ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
        reflectedGradient (fun z => f (WithLp.toLp 2 z)) ∧
      Wkp.iteratedGradient 1 U =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
        reflectedHessian (fun z => f (WithLp.toLp 2 z)) ∧
      Wkp.value 2 U =ᵐ[(volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)] Wkp.value 2 u := by
  let F : ℝ × ℝ → ℝ := fun z => f (WithLp.toLp 2 z)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    hf.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff
  have hrepF : Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] fun x => F x.ofLp := by
    simpa only [F, WithLp.toLp_ofLp] using hrep
  have h0 := halfSpace_product_integrable_sq f (smooth_halfSpace_fields_memLp u f hf hrep).1
  obtain ⟨U, hv, hg, hH, hr⟩ := exists_smooth_reflection_extension u F hF hrepF h0
    (smooth_product_first_integrable u f hf hrep (1,0))
    (smooth_product_first_integrable u f hf hrep (0,1))
    (smooth_product_second_integrable u f hf hrep (1,0) (1,0))
    (smooth_product_second_integrable u f hf hrep (1,0) (0,1))
    (smooth_product_second_integrable u f hf hrep (0,1) (1,0))
    (smooth_product_second_integrable u f hf hrep (0,1) (0,1))
  exact ⟨U, hv, hg, hH, hr⟩

#print axioms smooth_product_first_integrable
#print axioms smooth_product_second_integrable
#print axioms smooth_class_has_reflection_extension
end PLaplaceGenus
