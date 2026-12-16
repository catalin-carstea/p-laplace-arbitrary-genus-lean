import TauCeti.AlgebraicTopology.Cohomology.Relative

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace PLaplaceGenus

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  {Y : SSet.{w}} {P Q : SSetPair.{w}}

/-- Pull a relative cochain to the ambient chains of a map into the
relative pair's ambient space. -/
def ambientCochainPull (f : Y ⟶ P.right) :
    (P.chainComplex R).linearYonedaObj k M ⟶ (Y.chainComplex R).linearYonedaObj k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map ((SSet.chainComplexMap f R) ≫ P.chainComplexπ R).op

@[reassoc]
theorem ambientCochainPull_naturality (g : P ⟶ Q) (f : Y ⟶ P.right) :
    SSetPair.cochainComplexMap (R := R) (k := k) (M := M) g ≫
      ambientCochainPull R k M f =
    ambientCochainPull R k M (f ≫ g.right) := by
  unfold ambientCochainPull SSetPair.cochainComplexMap
  erw [← Functor.map_comp]
  change (TauCeti.ChainComplex.linearYonedaFunctor k M).map
      ((SSet.chainComplexMap f R ≫ P.chainComplexπ R) ≫ SSetPair.chainComplexMap g R).op = _
  congr 1
  erw [Category.assoc, ← SSetPair.chainComplexπ_naturality, ← Category.assoc, ← Functor.map_comp]

theorem ambientCochainPull_f_apply (f : Y ⟶ P.right) (p : ℕ)
    (φ : ((P.chainComplex R).linearYonedaObj k M).X p) :
    (ambientCochainPull R k M f).f p φ =
      (SSet.chainComplexMap f R).f p ≫ (P.chainComplexπ R).f p ≫ φ := by
  rw [ambientCochainPull,TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply]
  change (SSet.chainComplexMap f R ≫ P.chainComplexπ R).f p ≫ φ = _
  erw [HomologicalComplex.comp_f,Category.assoc]

theorem ambientCochainPull_map_apply (g : P ⟶ Q) (f : Y ⟶ P.right) (p : ℕ)
    (u : ((Q.chainComplex R).linearYonedaObj k M).X p) :
    (ambientCochainPull R k M f).f p
      ((SSetPair.cochainComplexMap (R := R) (k := k) (M := M) g).f p u) =
    (ambientCochainPull R k M (f ≫ g.right)).f p u :=
  ConcreteCategory.congr_hom (congrArg (fun c => c.f p) (ambientCochainPull_naturality R k M g f)) u

/-- A relative cochain pulled back to an ambient space vanishes along
every map whose image comes from the subspace of the relative pair. -/
theorem ambientCochainPull_vanishes {Z : SSet.{w}} (f : Y ⟶ P.right) (i : Z ⟶ Y)
    (g : Z ⟶ P.left) (h : i ≫ f = g ≫ P.hom) (p : ℕ)
    (φ : ((P.chainComplex R).linearYonedaObj k M).X p) :
    (SSet.chainComplexMap i R).f p ≫ (ambientCochainPull R k M f).f p φ = 0 := by
  rw [ambientCochainPull_f_apply, ← Category.assoc, ← HomologicalComplex.comp_f,
    ← Functor.map_comp, h, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]
  erw [P.chainComplex_condition_f_assoc, zero_comp, comp_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.ambientCochainPull_naturality
