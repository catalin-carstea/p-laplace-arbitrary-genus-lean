import HalfSpaceProductLp
import TauCeti.MeasureTheory.Function.Lp.Norm
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- The positive-half-plane product integral is the canonical half-space integral. -/
theorem halfSpace_product_integral (f : ReflectionPlane → ℝ) :
    (∫ z : ℝ × ℝ, f (WithLp.toLp 2 z) ∂((volume.restrict (Ioi 0)).prod volume)) =
      ∫ x : ReflectionPlane in normalHalfSpace (E := ℝ) 0, f x := by
  have hpre : (WithLp.toLp 2 : ℝ × ℝ → ReflectionPlane) ⁻¹'
      (normalHalfSpace (E := ℝ) 0 : Set ReflectionPlane) = Ioi (0 : ℝ) ×ˢ univ := by
    ext z
    simp [mem_normalHalfSpace]
  have hp := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage
    (normalHalfSpace (E := ℝ) 0).isOpen.measurableSet
  rw [hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hp
  have he := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toHomeomorph.measurableEmbedding
  have hi := hp.integral_comp he f
  convert hi using 1

/-- For an L² class represented by a product-coordinate field, its squared
canonical norm is the product integral of the square. -/
theorem fullPlane_norm_sq_product (v : Lp ℝ 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
    (f : ℝ × ℝ → ℝ)
    (hv : v =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      fun x => f x.ofLp) :
    ‖v‖ ^ 2 = ∫ z : ℝ × ℝ, f z ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have he : (∫ x : ReflectionPlane, ‖v x‖ ^ 2 ∂(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)) =
      ∫ x : ReflectionPlane, f x.ofLp ^ 2 := by
    have hv' : (v : ReflectionPlane → ℝ) =ᵐ[(volume : Measure ReflectionPlane)] fun x => f x.ofLp := by
      convert hv using 1
      simp only [Opens.coe_top, Measure.restrict_univ]
    simp only [Opens.coe_top, Measure.restrict_univ]
    apply integral_congr_ae
    filter_upwards [hv'] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [he]
  have hi := (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toHomeomorph.measurableEmbedding
    (fun x : ReflectionPlane => f x.ofLp ^ 2)
  convert hi.symm using 1

/-- A half-space scalar L² norm is the positive product-plane square integral
of any product-coordinate representative. -/
theorem halfSpace_norm_sq_product
    (v : Lp ℝ 2 ((volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)))
    (f : ℝ × ℝ → ℝ)
    (hv : v =ᵐ[(volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)]
      fun x => f x.ofLp) :
    ‖v‖ ^ 2 = ∫ z : ℝ × ℝ, f z ^ 2 ∂((volume.restrict (Ioi 0)).prod volume) := by
  have hp := halfSpace_product_integral (fun x => f x.ofLp ^ 2)
  rw [← Lp.integral_norm_sq_eq_norm_sq, hp]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

#print axioms halfSpace_norm_sq_product
#print axioms halfSpace_product_integral
#print axioms fullPlane_norm_sq_product
end PLaplaceGenus
