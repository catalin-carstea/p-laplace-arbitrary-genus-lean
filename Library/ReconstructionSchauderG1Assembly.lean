import ReconstructionSchauderG1Interior

/-!
# Reconstruction, G1: assembly

G1 (`ReconstructionFlatDivergenceSchauderPremise`) is reduced to the single open premise
`ReconstructionFlatDivergenceSchauderFacePremise`: the Hölder seminorm estimate of the gradient
on the half-size flat half ball at a **face centre**, with **zero** face data, for an a-priori
`C^{1,β}` weak solution (Gilbarg–Trudinger, Theorem 8.33 for a flat boundary portion, in its
a-priori form; the constant depends only on `β, λ, Λ, r`).

The chain of proved reductions:

* `reconstructionFlatDivergenceSchauderPremise_of_zero` (`ReconstructionSchauderG1Data`):
  general face data `φ` → zero face data;
* `reconstructionFlatDivergenceSchauderZeroPremise_of_core` (`ReconstructionSchauderG1Cover`):
  arbitrary centres → face centres and interior balls (covering, uniform in `q₀`);
* `reconstructionFlatDivergenceSchauderCorePremise_of_seminorm`
  (`ReconstructionSchauderG1Interp`): sup bound of the gradient by interpolation;
* `rs_interior_seminorm` (`ReconstructionSchauderG1Interior`): the interior balls, from Tau
  Ceti's interior Schauder estimate and Caccioppoli's inequality.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **Flat-boundary Schauder premise at face centres** (open; general linear regularity,
Gilbarg–Trudinger, Theorem 8.33, flat boundary portion, zero Dirichlet data, a-priori form).
For `0 < β < 1`, `λ > 0`, `Λ` and `r > 0` there is `C` such that for every face centre `q₀`
(`q₀ 0 = 0`) and all data of `RSZeroData` on the flat half ball of radius `r` at `q₀` (in
particular `w = 0` on the face and `g` already `β`-Hölder with some constant), the gradient `g` is
`β`-Hölder with constant `C M` on the closed half ball of radius `r/2`. -/
def ReconstructionFlatDivergenceSchauderFacePremise : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (lam Lam r : ℝ), 0 < lam → 0 < r → ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
    q₀ 0 = 0 → RSZeroData β lam Lam r q₀ a f g w M Kg →
    HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ (r / 2))

/-- The seminorm form of the core premise from the face premise and the interior case. -/
theorem reconstructionFlatDivergenceSchauderSeminormPremise_of_face
    (h : ReconstructionFlatDivergenceSchauderFacePremise) :
    ReconstructionFlatDivergenceSchauderSeminormPremise := by
  intro β hβ hβ1 lam Lam r hlam hr
  obtain ⟨CF, hCF⟩ := h β hβ hβ1 lam Lam r hlam hr
  obtain ⟨CI, hCI⟩ := rs_interior_seminorm β hβ hβ1 lam Lam r hlam hr
  refine ⟨max CF CI, ?_⟩
  intro q₀ a f g w M Kg hc d
  have hmono : ∀ C : ℝ, C ≤ max CF CI →
      HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ (r / 2)) →
      HolderOnWith (max CF CI * M).toNNReal β g (rrClosedPatch q₀ (r / 2)) :=
    fun C hC hH => hH.mono_const (Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right hC M.coe_nonneg))
  rcases hc with h0 | h0
  · exact hmono CF (le_max_left _ _) (hCF q₀ a f g w M Kg h0 d)
  · exact hmono CI (le_max_right _ _) (hCI q₀ a f g w M Kg h0 d)

/-- **G1 from the face premise.** -/
theorem reconstructionFlatDivergenceSchauderPremise_of_face
    (h : ReconstructionFlatDivergenceSchauderFacePremise) :
    ReconstructionFlatDivergenceSchauderPremise :=
  reconstructionFlatDivergenceSchauderPremise_of_core
    (reconstructionFlatDivergenceSchauderCorePremise_of_seminorm
      (reconstructionFlatDivergenceSchauderSeminormPremise_of_face h))

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderSeminormPremise_of_face
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderPremise_of_face
