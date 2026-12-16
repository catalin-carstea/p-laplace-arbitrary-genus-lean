import SingularRationalCoefficientComparison
import TauCeti.Algebra.Homology.ModuleCat.Basic

noncomputable section

open CategoryTheory HomologicalComplex

namespace PLaplaceGenus.RationalCochains

abbrev restriction := rationalCoefficientRestriction

variable {c : ComplexShape ℕ} (K : HomologicalComplex (ModuleCat.{0} ℚ) c)

/-- The cycles comparison associated to restricting scalars. -/
def restrictionCyclesIso (n : ℕ) :
    ((restriction.mapHomologicalComplex c).obj K).cycles n ≅ restriction.obj (K.cycles n) :=
  (K.sc n).mapCyclesIso restriction

/-- The homology comparison associated to restricting scalars. -/
def restrictionHomologyIso (n : ℕ) :
    ((restriction.mapHomologicalComplex c).obj K).homology n ≅ restriction.obj (K.homology n) :=
  (K.sc n).mapHomologyIso restriction

@[reassoc]
theorem restrictionCyclesIso_iCycles (n : ℕ) :
    (restrictionCyclesIso K n).hom ≫ restriction.map (K.iCycles n) =
      ((restriction.mapHomologicalComplex c).obj K).iCycles n :=
  (K.sc n).mapCyclesIso_hom_iCycles restriction

@[reassoc]
theorem restrictionCyclesIso_inv_iCycles (n : ℕ) :
    (restrictionCyclesIso K n).inv ≫ ((restriction.mapHomologicalComplex c).obj K).iCycles n =
      restriction.map (K.iCycles n) := by
  rw [← restrictionCyclesIso_iCycles, Iso.inv_hom_id_assoc]

@[reassoc]
theorem restrictionCyclesIso_homologyπ (n : ℕ) :
    ((restriction.mapHomologicalComplex c).obj K).homologyπ n ≫ (restrictionHomologyIso K n).hom =
      (restrictionCyclesIso K n).hom ≫ restriction.map (K.homologyπ n) := by
  let S := K.sc n
  change (S.map restriction).homologyπ ≫ (S.mapHomologyIso restriction).hom =
    (S.mapCyclesIso restriction).hom ≫ restriction.map S.homologyπ
  let hl := S.homologyData.left
  rw [hl.mapHomologyIso_eq, hl.mapCyclesIso_eq]
  change (S.map restriction).homologyπ ≫ ((hl.map restriction).homologyIso.hom ≫
      restriction.map hl.homologyIso.inv) =
    ((hl.map restriction).cyclesIso.hom ≫ restriction.map hl.cyclesIso.inv) ≫
      restriction.map S.homologyπ
  erw [← Category.assoc, (hl.map restriction).homologyπ_comp_homologyIso_hom,
    Category.assoc, Category.assoc]
  change (hl.map restriction).cyclesIso.hom ≫ restriction.map hl.π ≫
      restriction.map hl.homologyIso.inv =
    (hl.map restriction).cyclesIso.hom ≫ restriction.map hl.cyclesIso.inv ≫
      restriction.map S.homologyπ
  erw [← Functor.map_comp, ← Functor.map_comp, hl.π_comp_homologyIso_inv]

@[reassoc]
theorem restrictionCyclesIso_inv_homologyπ (n : ℕ) :
    (restrictionCyclesIso K n).inv ≫ ((restriction.mapHomologicalComplex c).obj K).homologyπ n =
      restriction.map (K.homologyπ n) ≫ (restrictionHomologyIso K n).inv := by
  rw [← cancel_mono (restrictionHomologyIso K n).hom, Category.assoc,
    restrictionCyclesIso_homologyπ, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end PLaplaceGenus.RationalCochains

#print axioms PLaplaceGenus.RationalCochains.restrictionCyclesIso_homologyπ
