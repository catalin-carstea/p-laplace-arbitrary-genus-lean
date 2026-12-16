import TauCeti.Analysis.Sobolev.W1p.Symmetry
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2600000 in
/-- A tangential derivative of the full gradient gives a full Sobolev
jet for the tangential gradient component, by symmetry of the original
potential's second distributional derivatives. -/
theorem exists_W12_tangentialGradient_of_weakTangential
    {Ω : Opens E} (u : W1p Vol Ω 2) {T : E → E}
    (hT : MemLp T 2 ((Vol).restrict (Ω : Set E)))
    (hTan : HasWeakLineDerivOn Vol Ω (W1p.gradient u) T (e 1)) :
    ∃ q : W1p Vol Ω 2, (W1p.value q : E → ℝ) =ᵐ[(Vol).restrict (Ω : Set E)] fun x => W1p.gradient u x 1 := by
  let a := fun x => W1p.gradient u x 1
  let T₀ := fun x => T x 0
  let T₁ := fun x => T x 1
  let C (i : Fin 2) : E →L[ℝ] ℝ := innerSL ℝ (e i)
  have hInner (i : Fin 2) (x : E) : inner ℝ x (e i) = x i :=
    EuclideanSpace.inner_basisFun_real _ x i
  have hRead (i : Fin 2) (x : E) : C i x = x i := by
    change inner ℝ (e i) x = _
    rw [real_inner_comm, hInner]
  have hAp : MemLp a 2 ((Vol).restrict (Ω : Set E)) :=
    ((C 1).comp_memLp' (Lp.memLp (W1p.gradient u))).ae_eq
      (Eventually.of_forall fun x => hRead 1 _)
  have hTp (i : Fin 2) : MemLp (fun x => T x i) 2 ((Vol).restrict (Ω : Set E)) :=
    ((C i).comp_memLp' hT).ae_eq (Eventually.of_forall fun x => hRead i _)
  have hD₁ : HasWeakLineDerivOn Vol Ω a T₁ (e 1) := by
    simpa only [Function.comp_apply, hRead] using hTan.clm_comp (C 1)
  have hc : HasWeakLineDerivOn Vol Ω (fun x => inner ℝ (W1p.gradient u x) (e 0)) T₀ (e 1) := by
    simpa only [Function.comp_apply, hRead, hInner] using hTan.clm_comp (C 0)
  have hD₀ : HasWeakLineDerivOn Vol Ω a T₀ (e 0) := by
    simpa only [hInner] using W1p.hasWeakLineDerivOn_inner_gradient_comm (U := u) hc
  let D := fun x => T₀ x • C 0 + T₁ x • C 1
  have hD : HasWeakFDerivOn Vol Ω a D := by
    apply e.toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hAp.locallyIntegrable (by norm_num)))
    intro i
    fin_cases i
    · have h : (fun x => D x (e 0)) = T₀ := by
        funext x
        change T₀ x * inner ℝ (e 0) (e 0) + T₁ x * inner ℝ (e 1) (e 0) = T₀ x
        rw [e.inner_eq_ite, e.inner_eq_ite]
        norm_num
      change HasWeakLineDerivOn Vol Ω a (fun x => D x (e 0)) (e 0)
      rw [h]
      exact hD₀
    · have h : (fun x => D x (e 1)) = T₁ := by
        funext x
        change T₀ x * inner ℝ (e 0) (e 1) + T₁ x * inner ℝ (e 1) (e 1) = T₁ x
        rw [e.inner_eq_ite, e.inner_eq_ite]
        norm_num
      change HasWeakLineDerivOn Vol Ω a (fun x => D x (e 1)) (e 1)
      rw [h]
      exact hD₁
  have hD₂ : MemLp D 2 ((Vol).restrict (Ω : Set E)) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (C 0)).comp_memLp' (hTp 0)).add
      ((ContinuousLinearMap.toSpanSingleton ℝ (C 1)).comp_memLp' (hTp 1))
  obtain ⟨w, hw, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hAp hD₂ hD
  exact ⟨w, hw⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_W12_tangentialGradient_of_weakTangential
