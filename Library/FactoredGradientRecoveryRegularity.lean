import FactoredFluxSmoothness
import Mathlib.Analysis.Calculus.Gradient.Basic

open Filter Set Function TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E

private theorem factoredFlux_eq_zero_of_transform_eq_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (a : ℝ) (L : F →L[ℝ] F) (v : F) (h : L v = 0) :
    factoredGradientFlux a L v = 0 := by
  unfold factoredGradientFlux
  rw [h, radialGradientPower, smul_zero, map_zero]

set_option maxHeartbeats 600000 in
/-- Regularity is preserved by the conjugate-gradient relation away
from a critical point of the recovered potential. -/
theorem contDiffOn_succ_offCritical_of_factored_gradient_recovery
    {n : ℕ∞ω} (hn : n ≠ ω) {V : Opens E} {p : ℝ} {C : M} {L : E → M}
    (hL : ContDiffOn ℝ n L V)
    {v w : E → ℝ} (hv : ContDiffOn ℝ 1 v V)
    (hw : ContDiffOn ℝ (n + 1) w ((V : Set E) ∩ {x | ∇ w x ≠ 0}))
    (hEq : EqOn (∇ v) (fun x => C (factoredGradientFlux (p - 2) (L x) (∇ w x))) V) :
    ContDiffOn ℝ (n + 1) v ((V : Set E) ∩ {x | ∇ v x ≠ 0}) := by
  let S := (V : Set E) ∩ {x | ∇ v x ≠ 0}
  have hvGradC : ContinuousOn (∇ v) V :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen V.isOpen le_rfl)
  have hS : IsOpen S := hvGradC.isOpen_inter_preimage V.isOpen isOpen_compl_singleton
  have hLV (x : E) (hx : x ∈ S) : L x (∇ w x) ≠ 0 := by
    intro hz
    apply hx.2
    calc
      ∇ v x = C (factoredGradientFlux (p - 2) (L x) (∇ w x)) := hEq hx.1
      _ = 0 := (congrArg (fun y : E => C y)
        (factoredFlux_eq_zero_of_transform_eq_zero (p - 2) (L x) (∇ w x) hz)).trans (map_zero C)
  have hW : S ⊆ (V : Set E) ∩ {x | ∇ w x ≠ 0} := fun x hx =>
    ⟨hx.1, fun h => hLV x hx ((congrArg (fun v : E => L x v) h).trans (map_zero (L x)))⟩
  let Td := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hwGrad : ContDiffOn ℝ n (∇ w) S :=
    Td.contDiff.comp_contDiffOn ((hw.mono hW).fderiv_of_isOpen hS le_rfl)
  let F := fun z : M × E => factoredGradientFlux (p - 2) z.1 z.2
  let Z := fun x : E => (L x, ∇ w x)
  let A := {z : M × E | z.1 z.2 ≠ 0}
  have hF : ContDiffOn ℝ n F A := contDiffOn_factoredGradientFlux_off_zero p
  have hZ : ContDiffOn ℝ n Z S := (hL.mono inter_subset_left).prodMk hwGrad
  have hMap : MapsTo Z S A := hLV
  have hFlux : ContDiffOn ℝ n (F ∘ Z) S := hF.comp hZ hMap
  have hCF : ContDiffOn ℝ n (C ∘ F ∘ Z) S := C.contDiff.comp_contDiffOn hFlux
  have hvEq : EqOn (∇ v) (C ∘ F ∘ Z) S := hEq.mono inter_subset_left
  have hvGrad : ContDiffOn ℝ n (∇ v) S := hCF.congr hvEq
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨(hv.differentiableOn one_ne_zero).mono inter_subset_left, (fun h => (hn h).elim), ?_⟩
  rw [show fderiv ℝ v = (innerSL ℝ) ∘ ∇ v from funext fun x => (toDual_gradient (f := v) (x := x)).symm]
  exact (innerSL ℝ).contDiff.comp_contDiffOn hvGrad

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_succ_offCritical_of_factored_gradient_recovery
