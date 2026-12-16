import SingularRationalCochainComparison
import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic

noncomputable section

open CategoryTheory Limits HomologicalComplex MonoidalCategory AlgebraicTopology
open scoped Simplicial TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace PLaplaceGenus.RationalCochains

private abbrev Y (X : TopCat.{0}) := TopCat.toSSet.obj X

private theorem generator_inv (X : TopCat.{0}) (p : ℕ) (σ : (Y X) _⦋p⦌) :
    (Y X).ιChainComplex σ ≫ (singularRationalCoefficientChainIso Q₀ X).inv.f p =
      F.map ((Y X).ιChainComplex (R := Q₀) σ) := by
  have h := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
    (Y X) F (R := Q₀) σ
  let e := (SSet.chainComplexFunctorObjCompMapIso F Q₀).app (Y X)
  have hid : e.hom.f p ≫ e.inv.f p = 𝟙 _ := congrArg (fun f => f.f p) e.hom_inv_id
  have hr := congrArg (fun f => f ≫ e.inv.f p) h.symm
  exact hr.trans (by
    change (F.map ((Y X).ιChainComplex (R := Q₀) σ) ≫ e.hom.f p) ≫ e.inv.f p = _
    erw [Category.assoc,hid,Category.comp_id])

private theorem coefficient_pairing
    (vZ : Z₀ ⟶ QZ) (vQ : Q₀ ⟶ Q₀)
    (h : ∀ a : ULift.{0} ℤ, vZ a = vQ (a.down : ℚ)) :
    (ρ_ Z₀).inv ≫ (vZ ▷ (𝟙_ (ModuleCat.{0} ℤ))) ≫ (ρ_ QZ).hom =
      rationalCoefficientCast ≫ F.map ((λ_ Q₀).inv ≫ (vQ ▷ Q₀) ≫ (λ_ Q₀).hom) := by
  rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  apply ConcreteCategory.hom_ext
  intro a
  change ULift.{0} ℤ at a
  change vZ a =
    ((λ_ Q₀).inv ≫ (vQ ▷ Q₀) ≫ (λ_ Q₀).hom) (a.down : ℚ)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change vZ a = (vQ 1 : ℚ) * (a.down : ℚ)
  exact (h a).trans
    (((congrArg vQ.hom (mul_one (a.down : ℚ))).symm.trans
      (vQ.hom.map_smul (a.down : ℚ) (1 : ℚ))).trans (mul_comm _ _))

/-- The actual Alexander–Whitney cap operation commutes at chain level
with the integral-to-rational comparison and cochain restriction. -/
theorem capChain_cochainChange (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (φ : (QC X).X p ⟶ Q₀) :
    TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal (ρ_ Z₀).inv)
      ((Y X).chainComplexPairing (ρ_ QZ).hom) p q n h (cochainChange X p φ) ≫
        (singularRationalCoefficientChainIso Q₀ X).inv.f q =
    (cc X).f n ≫ F.map (TauCeti.ChainComplex.capChain ℚ
      (X.alexanderWhitneyDiagonal (λ_ Q₀).inv) ((Y X).chainComplexPairing (λ_ Q₀).hom)
      p q n h φ) := by
  apply (Y X).isColimitChainComplexXCofan Z₀ n |>.hom_ext
  intro ⟨σ⟩
  let s₀ := (Y X).map (SimplexCategory.subinterval 0 p (by omega : 0 + p ≤ n)).op σ
  let s₁ := (Y X).map (SimplexCategory.subinterval p q (by omega : p + q ≤ n)).op σ
  let vZ : Z₀ ⟶ QZ := (Y X).ιChainComplex s₀ ≫ (cochainChange X p φ : (ZC X).X p ⟶ QZ)
  let vQ : Q₀ ⟶ Q₀ := (Y X).ιChainComplex s₀ ≫ φ
  have hv : ∀ a : ULift.{0} ℤ, vZ a = vQ (a.down : ℚ) :=
    cochainChange_generator X p φ s₀
  let ϕZ := (ρ_ Z₀).inv ≫ (vZ ▷ (𝟙_ (ModuleCat.{0} ℤ))) ≫ (ρ_ QZ).hom
  let ϕQ := (λ_ Q₀).inv ≫ (vQ ▷ Q₀) ≫ (λ_ Q₀).hom
  let cz := TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal (ρ_ Z₀).inv)
    ((Y X).chainComplexPairing (ρ_ QZ).hom) p q n h (cochainChange X p φ)
  let cq := TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ Q₀).inv)
    ((Y X).chainComplexPairing (λ_ Q₀).hom) p q n h φ
  let i := (singularRationalCoefficientChainIso Q₀ X).inv.f q
  let j : Z₀ ⟶ (ZC X).X n := (Y X).ιChainComplex σ
  let jZ : QZ ⟶ ((Y X).chainComplex QZ).X q := (Y X).ιChainComplex s₁
  let jQ : Q₀ ⟶ (QC X).X q := (Y X).ιChainComplex s₁
  let kQ : Q₀ ⟶ (QC X).X n := (Y X).ιChainComplex σ
  have hZ : j ≫ cz = ϕZ ≫ jZ := by
    unfold ϕZ
    erw [Category.assoc,Category.assoc]
    exact TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := ℤ) X
      (ρ_ Z₀).inv (ρ_ QZ).hom p q n h (cochainChange X p φ) σ
  have hQ : kQ ≫ cq = ϕQ ≫ jQ := by
    unfold ϕQ
    erw [Category.assoc,Category.assoc]
    exact TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := ℚ) X
      (λ_ Q₀).inv (λ_ Q₀).hom p q n h φ σ
  have hi : jZ ≫ i = F.map jQ := generator_inv X q s₁
  have hc : ϕZ = rationalCoefficientCast ≫ F.map ϕQ := coefficient_pairing vZ vQ hv
  have hk : j ≫ (cc X).f n = rationalCoefficientCast ≫ F.map kQ := generator_cc X n σ
  change j ≫ (cz ≫ i) = j ≫ (cc X).f n ≫ F.map cq
  have hLeft : j ≫ (cz ≫ i) = ϕZ ≫ F.map jQ := by
    erw [← Category.assoc, hZ, Category.assoc, hi]
    rfl
  have hRight : j ≫ (cc X).f n ≫ F.map cq = rationalCoefficientCast ≫ F.map (kQ ≫ cq) := by
    erw [← Category.assoc, hk, Category.assoc, ← Functor.map_comp]
  erw [hLeft, hRight, hc, hQ, Category.assoc]

end PLaplaceGenus.RationalCochains

#print axioms PLaplaceGenus.RationalCochains.capChain_cochainChange
