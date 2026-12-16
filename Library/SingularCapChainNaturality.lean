import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

namespace PLaplaceGenus

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
  {R S T M P : C} [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

private abbrev ch {X Y : TopCat.{w}} (f : X ⟶ Y) (B : C) :=
  SSet.chainComplexMap (TopCat.toSSet.map f) B

private abbrev cap (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C]
    (X : TopCat.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ P)
    (p q n : ℕ) (h : p + q = n) :=
  TauCeti.ChainComplex.capChain k (X.alexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj X).chainComplexPairing μ) p q n h

/-- Naturality of capping at the singular chain level. -/
theorem singularCapChain_naturality {X Y : TopCat.{w}} (f : X ⟶ Y)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ P) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj Y).chainComplex R).X p ⟶ M) :
    cap k X u μ p q n h ((ch f R).f p ≫ φ) ≫ (ch f P).f q =
      (ch f T).f n ≫ cap k Y u μ p q n h φ :=
  TauCeti.ChainComplex.capChain_naturality
    (Y.alexanderWhitneyDiagonal u) ((TopCat.toSSet.obj Y).chainComplexPairing μ)
    (X.alexanderWhitneyDiagonal u) ((TopCat.toSSet.obj X).chainComplexPairing μ)
    (ch f T) (ch f R) (ch f S) (ch f P)
    (TopCat.alexanderWhitneyDiagonal_naturality f u)
    (SSet.chainComplexPairing_naturality (TopCat.toSSet.map f) μ).symm p q n h φ

/-- Capping chains coming from a subspace where the cochain restricts
to zero gives the zero chain map. -/
theorem singularCapChain_comp_eq_zero_of_pullback {X Y : TopCat.{w}} (f : X ⟶ Y)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ P) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj Y).chainComplex R).X p ⟶ M)
    (hφ : (ch f R).f p ≫ φ = 0) :
    (ch f T).f n ≫ cap k Y u μ p q n h φ = 0 := by
  rw [← singularCapChain_naturality (k := k) f u μ p q n h φ, hφ,map_zero,zero_comp]

end PLaplaceGenus

#print axioms PLaplaceGenus.singularCapChain_comp_eq_zero_of_pullback
