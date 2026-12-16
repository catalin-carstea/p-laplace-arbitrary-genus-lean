import ReflectionWeakGraph
import TauCeti.Analysis.Sobolev.Wkp.Basic
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus
abbrev ReflectionPlane := WithLp 2 (ℝ × ℝ)

/-- The actual two-scale reflection forms a canonical full-plane W²,² graph as
soon as its three explicit fields are in L². -/
theorem exists_reflection_canonical_graph (u : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : MemLp (reflectedValue u) 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
    (hg : MemLp (reflectedGradient u) 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
    (hH : MemLp (reflectedHessian u) 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane))) :
    ∃ U : Wkp (volume : Measure ReflectionPlane) ⊤ 2 2,
      Wkp.value 2 U =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] reflectedValue u ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] reflectedGradient u ∧
      Wkp.iteratedGradient 1 U =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] reflectedHessian u := by
  let v0 := hv.toLp (reflectedValue u)
  let g0 := hg.toLp (reflectedGradient u)
  let H0 := hH.toLp (reflectedHessian u)
  have hweak0 : HasWeakFDerivOn (volume : Measure ReflectionPlane) ⊤ v0
      (fun x => innerSL ℝ (g0 x)) := by
    refine ((reflection_weak_value_withLp u hu).congr_ae ?_).congr_ae_deriv ?_
    · exact hv.coeFn_toLp.symm
    · filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
  let v1 : Wkp (volume : Measure ReflectionPlane) ⊤ 2 1 := W1p.mk v0 g0 hweak0
  have hvg : Wkp.iteratedGradient 0 v1 = g0 := by
    rw [Wkp.iteratedGradient_zero]
    exact W1p.gradient_mk v0 g0 hweak0
  have hweak1 : HasWeakFDerivOn (volume : Measure ReflectionPlane) ⊤
      (Wkp.iteratedGradient 0 v1) H0 := by
    refine ((reflection_weak_gradient_withLp u hu).congr_ae ?_).congr_ae_deriv ?_
    · rw [hvg]
      exact hg.coeFn_toLp.symm
    · exact hH.coeFn_toLp.symm
  let U : Wkp (volume : Measure ReflectionPlane) ⊤ 2 2 := Wkp.mk 0 v1 H0 hweak1
  refine ⟨U, ?_, ?_, ?_⟩
  · change Wkp.value (0 + 2) (Wkp.mk 0 v1 H0 hweak1) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] _
    rw [Wkp.value_mk, Wkp.value_one, W1p.value_mk]
    exact hv.coeFn_toLp
  · change Wkp.iteratedGradient 0 (Wkp.lowerOrder (0 + 1) (Wkp.mk 0 v1 H0 hweak1)) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] _
    rw [Wkp.lowerOrder_mk, Wkp.iteratedGradient_zero, W1p.gradient_mk]
    exact hg.coeFn_toLp
  · change Wkp.iteratedGradient (0 + 1) (Wkp.mk 0 v1 H0 hweak1) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)] _
    rw [Wkp.iteratedGradient_mk]
    exact hH.coeFn_toLp

#print axioms exists_reflection_canonical_graph
end PLaplaceGenus
