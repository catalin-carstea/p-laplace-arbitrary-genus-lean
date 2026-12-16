import PlanarWeakEquationRestriction

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

open Filter Set TopologicalSpace MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planar_wkp_restrict_value_eq_w1p {Ω V : Opens E} (hV : V ≤ Ω)
    (m : ℕ) (u : W1p volume Ω 2) (W : Wkp volume Ω 2 m)
    (hW : Wkp.value m W = W1p.value u) :
    Wkp.value m (Wkp.restrictL hV m W) = W1p.value (W1p.restrictL hV u) := by
  apply Lp.ext
  have h₁ := Wkp.value_restrictL_ae hV m W
  rw [hW] at h₁
  exact h₁.trans (W1p.value_restrictL_ae hV u).symm

theorem planar_weakLineDeriv_restrict_wkp {Ω V : Opens E} (hV : V ≤ Ω)
    {u : W1p volume Ω 2} {e : E} (m : ℕ) (D : Wkp volume Ω 2 m)
    (h : HasWeakLineDerivOn volume Ω (W1p.value u) (Wkp.value m D) e) :
    HasWeakLineDerivOn volume V (W1p.value (W1p.restrictL hV u))
      (Wkp.value m (Wkp.restrictL hV m D)) e :=
  (((h.mono hV).congr_ae (W1p.value_restrictL_ae hV u).symm).congr_ae_deriv
    (Wkp.value_restrictL_ae hV m D).symm)

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_wkp_restrict_value_eq_w1p
#print axioms PLaplaceGenus.planar_weakLineDeriv_restrict_wkp
