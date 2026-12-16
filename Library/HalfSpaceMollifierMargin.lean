import TauCeti.Analysis.Sobolev.Wkp.Mollification
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Convolution
namespace PLaplaceGenus
abbrev MollifierNormalPlane := WithLp 2 (ℝ × ℝ)

/-- A positive normal shift takes the half-space into itself. -/
theorem halfSpace_inward_maps (a t : ℝ) (ht : 0 ≤ t) :
    MapsTo (· + WithLp.toLp 2 (t, (0 : ℝ)))
      (normalHalfSpace (E := ℝ) a) (normalHalfSpace (E := ℝ) a) := by
  intro x hx
  simp only [SetLike.mem_coe, mem_normalHalfSpace] at hx ⊢
  simp only [WithLp.fst, WithLp.ofLp_add, Prod.fst_add] at hx ⊢
  linarith

/-- After an inward shift, a closed ball with radius strictly below the shift lies
inside the original half-space, uniformly for all points in the half-space. -/
theorem halfSpace_inward_closedBall_subset (a t r : ℝ) (htr : r ≤ t)
    (x : MollifierNormalPlane) (hx : x ∈ normalHalfSpace (E := ℝ) a) :
    Metric.closedBall (x + WithLp.toLp 2 (t, (0 : ℝ))) r ⊆ normalHalfSpace (E := ℝ) a := by
  intro y hy
  simp only [SetLike.mem_coe, mem_normalHalfSpace] at hx ⊢
  simp only [WithLp.fst] at hx ⊢
  have hd : ‖y - (x + WithLp.toLp 2 (t, (0 : ℝ)))‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  have hf := WithLp.norm_fst_le (x := y - (x + WithLp.toLp 2 (t, (0 : ℝ))))
  change ‖y.ofLp.1 - (x.ofLp.1 + t)‖ ≤ _ at hf
  rw [Real.norm_eq_abs] at hf
  have hl := neg_le_of_abs_le (hf.trans hd)
  linarith

/-- The mollified weak gradient has the mollified Hessian as its classical
Fréchet derivative at every inward-shifted half-space point. -/
theorem halfSpace_mollified_gradient_hasFDerivAt (a t : ℝ)
    (u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2)
    (phi : ContDiffBump (0 : MollifierNormalPlane)) (ht : phi.rOut ≤ t)
    (x : MollifierNormalPlane) (hx : x ∈ normalHalfSpace (E := ℝ) a) :
    HasFDerivAt
      ((((normalHalfSpace (E := ℝ) a : Opens MollifierNormalPlane) : Set MollifierNormalPlane).indicator
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : MollifierNormalPlane → IteratedGradient MollifierNormalPlane 0)) ⋆[
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] IteratedGradient MollifierNormalPlane 0 →L[ℝ]
            IteratedGradient MollifierNormalPlane 0).flip, volume] phi.normed volume)
      (((((normalHalfSpace (E := ℝ) a : Opens MollifierNormalPlane) : Set MollifierNormalPlane).indicator
        (Wkp.iteratedGradient 1 u : MollifierNormalPlane → IteratedGradient MollifierNormalPlane 1)) ⋆[
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] IteratedGradient MollifierNormalPlane 1 →L[ℝ]
            IteratedGradient MollifierNormalPlane 1).flip, volume] phi.normed volume)
        (x + WithLp.toLp 2 (t, (0 : ℝ)))) (x + WithLp.toLp 2 (t, (0 : ℝ))) := by
  exact Wkp.hasFDerivAt_indicator_convolution_normed_iteratedGradient 0 u phi _
    (halfSpace_inward_closedBall_subset a t phi.rOut ht x hx)

/-- The mollified value has the mollified weak gradient as its classical derivative
at every inward-shifted half-space point. -/
theorem halfSpace_mollified_value_hasFDerivAt (a t : ℝ)
    (u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 1)
    (phi : ContDiffBump (0 : MollifierNormalPlane)) (ht : phi.rOut ≤ t)
    (x : MollifierNormalPlane) (hx : x ∈ normalHalfSpace (E := ℝ) a) :
    HasFDerivAt
      ((((normalHalfSpace (E := ℝ) a : Opens MollifierNormalPlane) : Set MollifierNormalPlane).indicator
        (Wkp.value 1 u : MollifierNormalPlane → ℝ)) ⋆[
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume] phi.normed volume)
      (((((normalHalfSpace (E := ℝ) a : Opens MollifierNormalPlane) : Set MollifierNormalPlane).indicator
        (fun y => innerSL ℝ (Wkp.iteratedGradient 0 u y))) ⋆[
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (MollifierNormalPlane →L[ℝ] ℝ) →L[ℝ]
            MollifierNormalPlane →L[ℝ] ℝ).flip, volume] phi.normed volume)
        (x + WithLp.toLp 2 (t, (0 : ℝ)))) (x + WithLp.toLp 2 (t, (0 : ℝ))) := by
  exact Wkp.hasFDerivAt_indicator_convolution_normed_value u phi _
    (halfSpace_inward_closedBall_subset a t phi.rOut ht x hx)

#print axioms halfSpace_mollified_value_hasFDerivAt
#print axioms halfSpace_mollified_gradient_hasFDerivAt
#print axioms halfSpace_inward_maps
#print axioms halfSpace_inward_closedBall_subset
end PLaplaceGenus
