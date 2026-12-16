import PlanarTangentialGradientSobolev

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A scalar field with its two actual L² weak directional derivatives
assembled into a W¹,² potential. -/
theorem exists_planar_W12_of_weakLines
    {Ω : Opens E} {f : E → ℝ} {d : Fin 2 → E → ℝ}
    (hf : MemLp f 2 ((Vol).restrict (Ω : Set E)))
    (hd : ∀ i, MemLp (d i) 2 ((Vol).restrict (Ω : Set E)))
    (hD : ∀ i, HasWeakLineDerivOn Vol Ω f (d i) (e i)) :
    ∃ a : W1p Vol Ω 2, (W1p.value a : E → ℝ) =ᵐ[(Vol).restrict (Ω : Set E)] f := by
  let C (i : Fin 2) := innerSL ℝ (e i)
  let D := fun x => d 0 x • C 0 + d 1 x • C 1
  have hRead (i : Fin 2) (x : E) : D x (e i) = d i x := by
    fin_cases i
    · change d 0 x * ⟪e 0, e 0⟫_ℝ + d 1 x * ⟪e 1, e 0⟫_ℝ = d 0 x
      rw [e.inner_eq_ite, e.inner_eq_ite]
      norm_num
    · change d 0 x * ⟪e 0, e 1⟫_ℝ + d 1 x * ⟪e 1, e 1⟫_ℝ = d 1 x
      rw [e.inner_eq_ite, e.inner_eq_ite]
      norm_num
  have h := e.toBasis.hasWeakFDerivOn_of_forall (U := D)
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num)))
    (fun i => (hD i).congr_ae_deriv
      (Eventually.of_forall fun x => (hRead i x).symm))
  have hDLp : MemLp D 2 ((Vol).restrict (Ω : Set E)) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (C 0)).comp_memLp' (hd 0)).add
      ((ContinuousLinearMap.toSpanSingleton ℝ (C 1)).comp_memLp' (hd 1))
  obtain ⟨q, hq, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf hDLp h
  exact ⟨q, hq⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_planar_W12_of_weakLines
