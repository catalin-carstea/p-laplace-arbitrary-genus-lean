import SurfaceCapRationalFundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.Basic

noncomputable section

set_option maxHeartbeats 1200000

open CategoryTheory Limits HomologicalComplex MonoidalCategory AlgebraicTopology
open scoped Simplicial

namespace PLaplaceGenus

namespace RationalCochains

abbrev Z₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev Q₀ := 𝟙_ (ModuleCat.{0} ℚ)
abbrev F := rationalCoefficientRestriction
abbrev QZ := F.obj Q₀

abbrev ZC (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex Z₀
abbrev QC (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex Q₀
abbrev cc (X : TopCat.{0}) : ZC X ⟶ (F.mapHomologicalComplex (.down ℕ)).obj (QC X) :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map rationalCoefficientCast).app
    (TopCat.toSSet.obj X) ≫ (singularRationalCoefficientChainIso Q₀ X).inv

theorem generator_cc (X : TopCat.{0}) (p : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋p⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (cc X).f p =
      rationalCoefficientCast ≫ F.map ((TopCat.toSSet.obj X).ιChainComplex σ) := by
  unfold cc
  erw [HomologicalComplex.comp_f, SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc]
  have h := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
    (TopCat.toSSet.obj X) F (R := Q₀) σ
  let e := (SSet.chainComplexFunctorObjCompMapIso F Q₀).app (TopCat.toSSet.obj X)
  have hid : e.hom.f p ≫ e.inv.f p = 𝟙 _ := congrArg (fun f => f.f p) e.hom_inv_id
  have hl : (TopCat.toSSet.obj X).ιChainComplex σ ≫ e.inv.f p =
      F.map ((TopCat.toSSet.obj X).ιChainComplex σ) := by
    have h' := congrArg (fun f => f ≫ e.inv.f p) h.symm
    exact h'.trans (by
      change (F.map ((TopCat.toSSet.obj X).ιChainComplex σ) ≫ e.hom.f p) ≫ e.inv.f p = _
      erw [Category.assoc, hid, Category.comp_id])
  exact congrArg (rationalCoefficientCast ≫ ·) hl

abbrev QQ (X : TopCat.{0}) := X.singularCochainComplex Q₀ ℚ Q₀
abbrev ZQ (X : TopCat.{0}) := X.singularCochainComplex Z₀ ℤ QZ

def cochainChange (X : TopCat.{0}) (p : ℕ) :
    F.obj ((QQ X).X p) ⟶ (ZQ X).X p :=
  ModuleCat.ofHom ({
    toFun := fun g => (cc X).f p ≫ F.map g
    map_zero' := by change (cc X).f p ≫ F.map 0 = 0; rw [Functor.map_zero, comp_zero]
    map_add' := by
      intro g h
      change (cc X).f p ≫ F.map (g + h) = (cc X).f p ≫ F.map g + (cc X).f p ≫ F.map h
      erw [Functor.map_add, Preadditive.comp_add] } :
      F.obj ((QQ X).X p) →+ (ZQ X).X p).toIntLinearMap

theorem cochainChange_generator (X : TopCat.{0}) (p : ℕ)
    (g : (QC X).X p ⟶ Q₀) (σ : (TopCat.toSSet.obj X) _⦋p⦌) (a : ULift.{0} ℤ) :
    ((cochainChange X p g : (ZC X).X p ⟶ QZ)).hom ((TopCat.toSSet.obj X).ιChainComplex (R := Z₀) σ a) =
      g.hom ((TopCat.toSSet.obj X).ιChainComplex (R := Q₀) σ (a.down : ℚ)) := by
  change ((TopCat.toSSet.obj X).ιChainComplex σ ≫ (cc X).f p ≫ F.map g) a = _
  rw [← Category.assoc, generator_cc]
  rfl

theorem cochainChange_bijective (X : TopCat.{0}) (p : ℕ) :
    Function.Bijective (cochainChange X p) := by
  let Y := TopCat.toSSet.obj X
  constructor
  · intro f g hfg
    apply Y.isColimitChainComplexXCofan Q₀ p |>.hom_ext
    intro ⟨σ⟩
    apply ConcreteCategory.hom_ext
    intro a
    change ℚ at a
    let f' : (QC X).X p ⟶ Q₀ := f
    let g' : (QC X).X p ⟶ Q₀ := g
    let j := (Y.ιChainComplex (R := Q₀) σ).hom
    change f'.hom (j a) = g'.hom (j a)
    have h₁ := congrArg (fun c : (ZQ X).X p => (c : (ZC X).X p ⟶ QZ).hom
      (Y.ιChainComplex (R := Z₀) σ (ULift.up 1))) hfg
    have hu : f'.hom (j 1) = g'.hom (j 1) :=
      (cochainChange_generator X p f' σ (ULift.up 1)).symm.trans
        (h₁.trans (cochainChange_generator X p g' σ (ULift.up 1)))
    change (f'.hom.comp j) a = (g'.hom.comp j) a
    have ha : a • (1 : ℚ) = a := mul_one a
    exact ((congrArg (f'.hom.comp j) ha).symm.trans
      ((f'.hom.comp j).map_smul a 1)).trans
      ((congrArg (fun x => a • x) hu).trans
        (((g'.hom.comp j).map_smul a 1).symm.trans (congrArg (g'.hom.comp j) ha)))
  · intro f
    let s (σ : Y _⦋p⦌) : Q₀ ⟶ Q₀ := ModuleCat.ofHom {
      toFun := fun a => a * (show ℚ from (f : (ZC X).X p ⟶ QZ).hom
        (Y.ιChainComplex (R := Z₀) σ (ULift.up 1)))
      map_add' := fun a b => add_mul a b _
      map_smul' := fun a b => mul_assoc a b _ }
    let g : (QQ X).X p := Sigma.desc s
    refine ⟨g,?_⟩
    apply Y.isColimitChainComplexXCofan Z₀ p |>.hom_ext
    intro ⟨σ⟩
    apply ConcreteCategory.hom_ext
    intro a
    change (cochainChange X p g : (ZC X).X p ⟶ QZ).hom (Y.ιChainComplex (R := Z₀) σ a) =
      (f : (ZC X).X p ⟶ QZ).hom (Y.ιChainComplex (R := Z₀) σ a)
    rw [cochainChange_generator]
    change (Y.ιChainComplex σ ≫ Sigma.desc s) (a.down : ℚ) = _
    rw [SSet.ιChainComplex, Sigma.ι_comp_desc]
    change (a.down : ℚ) * (show ℚ from (f : (ZC X).X p ⟶ QZ).hom
        (Y.ιChainComplex (R := Z₀) σ (ULift.up 1))) = _
    have ha : a = a.down • (ULift.up 1 : ULift.{0} ℤ) := by
      apply ULift.ext
      exact (mul_one a.down).symm
    let j := (Y.ιChainComplex (R := Z₀) σ).hom
    let f' : (ZC X).X p ⟶ QZ := f
    have hsmul := (f'.hom.comp j).map_smul a.down (ULift.up 1)
    exact hsmul.symm.trans (congrArg (f'.hom.comp j) ha.symm)

/-- Restriction to the integral singular generators identifies rational
cochains with integral-linear cochains taking values in the rational module. -/
def singularRationalCochainIso (X : TopCat.{0}) :
    (F.mapHomologicalComplex (.up ℕ)).obj (QQ X) ≅ ZQ X := by
  let φ : (F.mapHomologicalComplex (.up ℕ)).obj (QQ X) ⟶ ZQ X :=
    { f := cochainChange X
      comm' := by
        intro i j _
        apply ConcreteCategory.hom_ext
        intro g
        symm
        change (cc X).f j ≫ F.map ((QC X).d j i ≫ g) =
          (ZC X).d j i ≫ (cc X).f i ≫ F.map g
        erw [Functor.map_comp]
        exact (reassoc_of% (cc X).comm j i) (F.map g) }
  haveI (i : ℕ) : IsIso (φ.f i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (cochainChange_bijective X i)
  letI := HomologicalComplex.Hom.isIso_of_components φ
  exact asIso φ

end RationalCochains

open RationalCochains

/-- The rational cohomology comparison is induced by the restriction
of actual rational cocycles to the integral singular generators. -/
def singularRationalCohomologyIso (X : TopCat.{0}) (p : ℕ) :
    F.obj (X.singularCohomology Q₀ ℚ Q₀ p) ≅ X.singularCohomology Z₀ ℤ QZ p :=
  ((QQ X).sc p |>.mapHomologyIso F).symm ≪≫
    (homologyFunctor _ _ p).mapIso (singularRationalCochainIso X)

end PLaplaceGenus

#print axioms PLaplaceGenus.singularRationalCohomologyIso
