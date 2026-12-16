import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.Leibniz

open Filter MeasureTheory TopologicalSpace TauCeti InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem of_normal_tangential (e : OrthonormalBasis (Fin 2) ℝ E) (z : E) :
    ⟪e 0, z⟫_ℝ • e 0 + ⟪e 1, z⟫_ℝ • e 1 = z := by
  classical
  simpa only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply] using e.sum_repr z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem twoBasis_apply (e : OrthonormalBasis (Fin 2) ℝ E) (L : E →L[ℝ] E) (z : E) :
    ⟪e 0, z⟫_ℝ • L (e 0) + ⟪e 1, z⟫_ℝ • L (e 1) = L z := by
  rw [← L.map_smul _ (e 0), ← L.map_smul _ (e 1), ← L.map_add, of_normal_tangential e]

set_option maxHeartbeats 1500000 in
/-- A smooth matrix field times a weak vector field has the ordinary
Leibniz derivative, expressed as an actual weak Fréchet derivative. -/
theorem twoBasis_hasWeakFDerivOn_smooth_coefficient
    (e : OrthonormalBasis (Fin 2) ℝ E)
    {U : Opens E} {u : E → E} {D : E → E →L[ℝ] E}
    (h : HasWeakFDerivOn volume U u D)
    {A : E → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A) :
    HasWeakFDerivOn volume U (fun x => A x (u x)) (fun x =>
      (A x).comp (D x) + ((ContinuousLinearMap.apply ℝ E (u x)).comp (fderiv ℝ A x))) := by
  let g (i : Fin 2) x := A x (e i)
  let G (i : Fin 2) := innerSL ℝ (e i)
  have hG (i : Fin 2) := (h.clm_comp (G i)).smul_contDiff
    ((ContinuousLinearMap.apply ℝ E (e i)).contDiff.comp hA :
      ContDiff ℝ ∞ (g i))
  have hsum := (hG 0).add (hG 1)
  refine (hsum.congr_ae (Eventually.of_forall fun x => ?_)).congr_ae_deriv
    (Eventually.of_forall fun x => ?_)
  · change ⟪e 0, u x⟫_ℝ • A x (e 0) + ⟪e 1, u x⟫_ℝ • A x (e 1) = A x (u x)
    exact twoBasis_apply e (A x) (u x)
  · apply ContinuousLinearMap.ext
    intro v
    have hfd (i : Fin 2) : fderiv ℝ (g i) x =
        (ContinuousLinearMap.apply ℝ E (e i)).comp (fderiv ℝ A x) :=
      ((ContinuousLinearMap.apply ℝ E (e i)).hasFDerivAt.comp x
        ((hA.differentiable (by simp) x).hasFDerivAt)).fderiv
    simp only [Pi.add_apply, add_apply, smul_apply, comp_apply, smulRight_apply, apply_apply,
      Function.comp_apply]
    change (⟪e 0, u x⟫_ℝ • fderiv ℝ (g 0) x v + ⟪e 0, D x v⟫_ℝ • A x (e 0)) +
      (⟪e 1, u x⟫_ℝ • fderiv ℝ (g 1) x v + ⟪e 1, D x v⟫_ℝ • A x (e 1)) = _
    rw [hfd 0, hfd 1]
    change (⟪e 0, u x⟫_ℝ • (fderiv ℝ A x v) (e 0) + ⟪e 0, D x v⟫_ℝ • A x (e 0)) +
      (⟪e 1, u x⟫_ℝ • (fderiv ℝ A x v) (e 1) + ⟪e 1, D x v⟫_ℝ • A x (e 1)) =
      A x (D x v) + (fderiv ℝ A x v) (u x)
    rw [add_add_add_comm, twoBasis_apply e (fderiv ℝ A x v) (u x),
      twoBasis_apply e (A x) (D x v), add_comm]

end PLaplaceGenus

#print axioms PLaplaceGenus.twoBasis_hasWeakFDerivOn_smooth_coefficient
