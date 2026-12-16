import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Distributions

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

/-- The divergence equation reconstructs the missing weak derivative of the
normal current from the tangential derivative of the tangential current. -/
theorem planar_hasWeakNormalCurrentDeriv
    {Ω : Opens E} {J₀ J₁ T : E → ℝ}
    (hJ₀ : LocallyIntegrableOn J₀ Ω Vol)
    (hTan : HasWeakLineDerivOn Vol Ω J₁ T (e 1))
    (hweak : ∀ φ : 𝓓(Ω, ℝ),
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x (e 0) • J₀ x) +
        (∫ x, lineDeriv ℝ (φ : E → ℝ) x (e 1) • J₁ x) = 0) :
    HasWeakLineDerivOn Vol Ω J₀ (-T) (e 0) := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hJ₀, hTan.locallyIntegrableOn_deriv.neg, ?_⟩
  intro φ
  have ht := hTan.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hw := hweak φ
  simp only [Pi.neg_apply, smul_neg, integral_neg, neg_neg]
  linarith only [ht, hw]

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_hasWeakNormalCurrentDeriv
