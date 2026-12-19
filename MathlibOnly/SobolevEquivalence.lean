module

public import MathlibOnly.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Basic

@[expose] public section
noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus.MathlibOnly

variable {μ : Measure Plane} [μ.IsAddHaarMeasure] {Ω : Opens Plane}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weak integration-by-parts definition is the released Sobolev graph. -/
theorem isSobolevJet_iff (J : JetLp μ Ω p) :
    IsSobolevJet J ↔ J ∈ TauCeti.w1pSubmodule μ Ω p := by
  rw [TauCeti.mem_w1pSubmodule_iff]
  simp only [IsSobolevJet, WeakJet, jetValue, jetGradient,
    TauCeti.Sobolev1JetLp.value_eq_compLpL, TauCeti.Sobolev1JetLp.gradient_eq_compLpL,
    TauCeti.Sobolev1JetLp.candidateWeakFDeriv_apply]
  simp only [real_inner_comm]

/-- The two graph presentations identify the underlying jet without any change of values. -/
def sobolevJetEquiv :
    {J : JetLp μ Ω p // IsSobolevJet J} ≃ TauCeti.w1pSubmodule μ Ω p where
  toFun J := ⟨J.1, (isSobolevJet_iff J.1).mp J.2⟩
  invFun J := ⟨J.1, (isSobolevJet_iff J.1).mpr J.2⟩
  left_inv J := Subtype.ext rfl
  right_inv J := Subtype.ext rfl

end PLaplaceGenus.MathlibOnly
