import SingularCapChainNaturality
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

namespace PLaplaceGenus

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private abbrev Z₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev Y (X : TopCat.{0}) := TopCat.toSSet.obj X
private abbrev C (X : TopCat.{0}) (L : ModuleCat.{0} ℤ) := (Y X).chainComplex L

private abbrev supportedCap (X : TopCat.{0}) (L : ModuleCat.{0} ℤ)
    (p q n : ℕ) (h : p + q = n) :=
  TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal (ρ_ Z₀).inv)
    ((Y X).chainComplexPairing (ρ_ L).hom) p q n h

/-- For a chain whose boundary lies where a cochain vanishes, the
boundary of its cap is the cap with the cochain coboundary, with sign
`(-1)^(p+1)`. -/
theorem supported_singularCapChain_boundary
    (X : TopCat.{0}) (L : ModuleCat.{0} ℤ) (A : Set X)
    (p q n : ℕ) (h : p + q = n)
    (φ : (C X Z₀).X p ⟶ L) (β : (C X Z₀).X (p + 1) ⟶ L)
    (hβ : (C X Z₀).d (p + 1) p ≫ φ = β)
    (z : (C X Z₀).X (n + 1)) (w : (C (TopCat.of A) Z₀).X n)
    (hφ : (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal A))) Z₀).f p ≫ φ = 0)
    (hz : (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal A))) Z₀).f n w = (C X Z₀).d (n + 1) n z) :
    (C X L).d (q + 1) q (supportedCap X L p (q + 1) (n + 1) (by omega) φ z) =
      ((-1 : ℤ) ^ (p + 1)) • (supportedCap X L (p + 1) q (n + 1) (by omega) β z) := by
  have hcap := ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.capChain_comp_d (k := ℤ)
      (X.alexanderWhitneyDiagonal (ρ_ Z₀).inv)
      ((Y X).chainComplexPairing (ρ_ L).hom) p q n h φ) z
  have hzero := ConcreteCategory.congr_hom
    (singularCapChain_comp_eq_zero_of_pullback (k := ℤ) (TopCat.ofHom (ContinuousMap.subtypeVal A))
      (ρ_ Z₀).inv (ρ_ L).hom p q n h φ hφ) w
  have hzero' : supportedCap X L p q n h φ ((C X Z₀).d (n + 1) n z) = 0 := by
    simpa only [ConcreteCategory.comp_apply, hz, ModuleCat.hom_zero, LinearMap.zero_apply] using hzero
  change (C X L).d (q + 1) q (supportedCap X L p (q + 1) (n + 1) (by omega) φ z) =
    ((-1 : ℤ)^p) •
      (supportedCap X L p q n h φ ((C X Z₀).d (n + 1) n z) -
        supportedCap X L (p + 1) q (n + 1) (by omega) ((C X Z₀).d (p + 1) p ≫ φ) z) at hcap
  rw [hβ,hzero',zero_sub] at hcap
  refine hcap.trans ?_
  change ((-1 : ℤ)^p) • -(supportedCap X L (p + 1) q (n + 1) (by omega) β z) = _
  rw [pow_succ, mul_neg, mul_one]
  exact zsmul_neg _ _ |>.trans (neg_zsmul _ _).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.supported_singularCapChain_boundary
