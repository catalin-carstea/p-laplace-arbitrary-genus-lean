import HalfSpaceMollifierMargin
import SmoothH2Graph
import MollifiedFieldLp
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Gradient
namespace PLaplaceGenus

/-- For any bump supported within the inward shift, the shifted mollified value,
gradient and Hessian form a canonical Sobolev graph with a globally smooth value. -/
theorem halfSpace_exists_mollified_graph (a t : ℝ)
    (u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2)
    (phi : ContDiffBump (0 : MollifierNormalPlane)) (ht : phi.rOut ≤ t) :
    ∃ v : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2,
      Wkp.value 2 v =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)]
        (fun x => Wkp.smoothField phi (Wkp.value 2 u) (x + WithLp.toLp 2 (t, (0 : ℝ)))) ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)]
        (fun x => Wkp.smoothField phi (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
          (x + WithLp.toLp 2 (t, (0 : ℝ)))) ∧
      Wkp.iteratedGradient 1 v =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)]
        (fun x => Wkp.smoothField phi (Wkp.iteratedGradient 1 u) (x + WithLp.toLp 2 (t, (0 : ℝ)))) := by
  let h : MollifierNormalPlane := WithLp.toLp 2 (t, (0 : ℝ))
  let f := Wkp.smoothField phi (Wkp.value 2 u)
  let g := Wkp.smoothField phi (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
  let H := Wkp.smoothField phi (Wkp.iteratedGradient 1 u)
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x => f (x + h)) :=
    (Wkp.contDiff_smoothField phi (Wkp.value 2 u)).comp (contDiff_id.add contDiff_const)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun x => g (x + h)) :=
    (Wkp.contDiff_smoothField phi (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).comp
      (contDiff_id.add contDiff_const)
  have hfg : ∀ x ∈ normalHalfSpace (E := ℝ) a,
      gradient (fun x => f (x + h)) x = g (x + h) := by
    intro x hx
    have hm := halfSpace_inward_closedBall_subset a t phi.rOut ht x hx
    have hg0 := Wkp.gradient_smoothField (Wkp.lowerOrder 1 u) phi (x + h) hm
    rw [← Wkp.value_succ] at hg0
    apply (InnerProductSpace.toDual ℝ MollifierNormalPlane).injective
    rw [toDual_gradient, fderiv_comp_add_right, ← toDual_gradient]
    exact congrArg _ hg0
  have hgH : ∀ x ∈ normalHalfSpace (E := ℝ) a,
      fderiv ℝ (fun x => g (x + h)) x = H (x + h) := by
    intro x hx
    rw [fderiv_comp_add_right]
    exact Wkp.fderiv_smoothField 0 u phi (x + h)
      (halfSpace_inward_closedBall_subset a t phi.rOut ht x hx)
  exact exists_H2_graph_of_smooth_fields hf hg hfg hgH
    (memLp_shifted_smoothField (by norm_num) phi (Wkp.value 2 u) h)
    (memLp_shifted_smoothField (by norm_num) phi (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) h)
    (memLp_shifted_smoothField (by norm_num) phi (Wkp.iteratedGradient 1 u) h)

#print axioms halfSpace_exists_mollified_graph
end PLaplaceGenus
