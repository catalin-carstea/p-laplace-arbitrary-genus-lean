import WolffModulatedPhysicalRead
import Proof.WolffParametricProfileResidual

noncomputable section
set_option maxHeartbeats 880000

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The residual of a prepared chart profile remains jointly smooth and
periodic after putting the modulation parameter on the wavelength diagonal. -/
theorem preparedProfileResidual_regular {p : ℝ}
    (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (Γ : E → ℝ) (hΓ : ContDiff ℝ ∞ (wolffDevelopedLogConductivity Γ))
    (W : ℝ × (ℝ × (E × ℝ)) → ℝ) (hW : ContDiff ℝ ∞ W)
    (hPer : ∀ t h q, Periodic (fun s => W (t,h,q,s)) (period p)) :
    let R (z : ℝ × (E × ℝ)) := jointProfileResidual p J
      (wolffDevelopedLogConductivity Γ) wolffDevelopedProfileDirection (W.curry z.1) z
    ContDiff ℝ ∞ R ∧ ∀ h q, Periodic (fun s => R (h,q,s)) (period p) := by
  dsimp only
  have hY (i : Fin 3) : ContDiff ℝ ∞ (wolffDevelopedProfileDirection i) := by
    fin_cases i <;> exact contDiff_const
  have hYper (i : Fin 3) (q : E) :
      Periodic (fun s => wolffDevelopedProfileDirection i (q,s)) (period p) := by
    fin_cases i <;> intro s <;> rfl
  refine ⟨?_,fun h q => ?_⟩
  · let f := parametricProfileResidual p J (wolffDevelopedLogConductivity Γ)
      wolffDevelopedProfileDirection W
    let j (z : ℝ × (E × ℝ)) : ℝ × (ℝ × (E × ℝ)) := (z.1,z)
    have hf : ContDiff ℝ ∞ f := contDiff_parametricProfileResidual p J hJ
      (wolffDevelopedLogConductivity Γ) hΓ wolffDevelopedProfileDirection hY W hW
    have hj : ContDiff ℝ ∞ j := contDiff_fst.prodMk contDiff_id
    change ContDiff ℝ ∞ (f ∘ j)
    exact hf.comp hj
  · exact jointProfileResidual_periodic p (period p) J (wolffDevelopedLogConductivity Γ)
      wolffDevelopedProfileDirection hYper (W.curry h) (hPer h) h q

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.preparedProfileResidual_regular
