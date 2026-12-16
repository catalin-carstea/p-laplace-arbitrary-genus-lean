import SingularRationalCapChain
import SurfaceCapDualityEuclidean
import SingularRationalHomologyCycles

noncomputable section

set_option maxHeartbeats 1400000

open CategoryTheory Limits HomologicalComplex MonoidalCategory AlgebraicTopology TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace PLaplaceGenus.RationalCochains

private abbrev Y (X : TopCat.{0}) := TopCat.toSSet.obj X

private abbrev cq (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n) :=
  X.singularCap ℚ (λ_ Q₀).inv (λ_ Q₀).hom p q n h

private abbrev cz (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n) :=
  X.singularCap ℤ (ρ_ Z₀).inv (ρ_ QZ).hom p q n h

private abbrev capCycleQ (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (a : (QQ X).cycles p) :=
  TauCeti.ChainComplex.capCycles ℚ (X.alexanderWhitneyDiagonal (λ_ Q₀).inv)
    ((Y X).chainComplexPairing (λ_ Q₀).hom) p q n h a

private abbrev capCycleZ (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (a : (ZQ X).cycles p) :=
  TauCeti.ChainComplex.capCycles ℤ (X.alexanderWhitneyDiagonal (ρ_ Z₀).inv)
    ((Y X).chainComplexPairing (ρ_ QZ).hom) p q n h a

private abbrev cocycleRestriction (X : TopCat.{0}) (p : ℕ) :=
  (restrictionCyclesIso (QQ X) p).inv ≫
    cyclesMap (singularRationalCochainIso X).hom p

private theorem iCycles_cocycleRestriction (X : TopCat.{0}) (p : ℕ)
    (a : (QQ X).cycles p) :
    (ZQ X).iCycles p (cocycleRestriction X p a) =
      cochainChange X p ((QQ X).iCycles p a) := by
  have h := ConcreteCategory.congr_hom
    (show cocycleRestriction X p ≫ (ZQ X).iCycles p =
      F.map ((QQ X).iCycles p) ≫ cochainChange X p from by
        unfold cocycleRestriction
        erw [Category.assoc, cyclesMap_i, restrictionCyclesIso_inv_iCycles_assoc]
        rfl) a
  exact h

private theorem homologyπ_cocycleRestriction (X : TopCat.{0}) (p : ℕ)
    (a : (QQ X).cycles p) :
    (ZQ X).homologyπ p (cocycleRestriction X p a) =
      (PLaplaceGenus.singularRationalCohomologyIso X p).hom ((QQ X).homologyπ p a) := by
  have h := ConcreteCategory.congr_hom
    (show cocycleRestriction X p ≫ (ZQ X).homologyπ p =
      F.map ((QQ X).homologyπ p) ≫ (PLaplaceGenus.singularRationalCohomologyIso X p).hom from by
        unfold cocycleRestriction
        erw [Category.assoc, ← homologyπ_naturality, restrictionCyclesIso_inv_homologyπ_assoc]
        rfl) a
  exact h

@[reassoc]
private theorem capCycle_restriction (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (a : (QQ X).cycles p) :
    capCycleZ X p q n h (cocycleRestriction X p a) ≫
        cyclesMap (singularRationalCoefficientChainIso Q₀ X).inv q ≫
        (restrictionCyclesIso (QC X) q).hom =
      cyclesMap (cc X) n ≫ (restrictionCyclesIso (QC X) n).hom ≫
        F.map (capCycleQ X p q n h a) := by
  let dQ := TauCeti.ChainComplex.capChain ℚ (X.alexanderWhitneyDiagonal (λ_ Q₀).inv)
    ((Y X).chainComplexPairing (λ_ Q₀).hom) p q n h ((QQ X).iCycles p a)
  have hR : F.map (capCycleQ X p q n h a) ≫ F.map ((QC X).iCycles q) =
      F.map ((QC X).iCycles n) ≫ F.map dQ := by
    erw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f => F.map f) (TauCeti.ChainComplex.capCycles_i (k := ℚ)
      (X.alexanderWhitneyDiagonal (λ_ Q₀).inv) ((Y X).chainComplexPairing (λ_ Q₀).hom) p q n h a)
  apply (cancel_mono (F.map ((QC X).iCycles q))).mp
  simp only [Category.assoc]
  erw [Category.assoc (cyclesMap (singularRationalCoefficientChainIso Q₀ X).inv q)
    (restrictionCyclesIso (QC X) q).hom (F.map ((QC X).iCycles q))]
  erw [restrictionCyclesIso_iCycles, cyclesMap_i, TauCeti.ChainComplex.capCycles_i_assoc,
    iCycles_cocycleRestriction, capChain_cochainChange, hR,
    restrictionCyclesIso_iCycles_assoc, cyclesMap_i_assoc]

private theorem cap_cocycleRestriction (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (b : (QQ X).cycles p) :
    cz X p q n h ((ZQ X).homologyπ p (cocycleRestriction X p b)) ≫
        (singularRationalCoefficientHomologyIso Q₀ X q).inv =
      homologyMap (cc X) n ≫ (restrictionHomologyIso (QC X) n).hom ≫
        F.map (cq X p q n h ((QQ X).homologyπ p b)) := by
  let bZ := cocycleRestriction X p b
  let e := singularRationalCoefficientChainIso Q₀ X
  let r := (restrictionCyclesIso (QC X) q).hom
  let πQ := F.map ((QC X).homologyπ q)
  let zCap := cz X p q n h ((ZQ X).homologyπ p bZ)
  let qCap : (QC X).homology n ⟶ (QC X).homology q :=
    cq X p q n h ((QQ X).homologyπ p b)
  let zCycle := capCycleZ X p q n h bZ
  let qCycle := capCycleQ X p q n h b
  have hCompare : (singularRationalCoefficientHomologyIso Q₀ X q).inv =
      homologyMap e.inv q ≫ (restrictionHomologyIso (QC X) q).hom := rfl
  have hNaturalL : ((Y X).chainComplex QZ).homologyπ q ≫
      (singularRationalCoefficientHomologyIso Q₀ X q).inv =
    cyclesMap e.inv q ≫ r ≫ πQ := by
    rw [hCompare]
    exact (homologyπ_naturality_assoc e.inv q _).trans
      (congrArg (cyclesMap e.inv q ≫ ·) (restrictionCyclesIso_homologyπ (QC X) q))
  have hCapL : (ZC X).homologyπ n ≫ zCap =
      zCycle ≫ ((Y X).chainComplex QZ).homologyπ q :=
    TopCat.singularCap_homologyπ X ℤ (ρ_ Z₀).inv (ρ_ QZ).hom p q n h bZ
  have hL : (ZC X).homologyπ n ≫ zCap ≫ (singularRationalCoefficientHomologyIso Q₀ X q).inv =
      zCycle ≫ cyclesMap e.inv q ≫ r ≫ πQ := by
    erw [← Category.assoc, hCapL, Category.assoc, hNaturalL]
    rfl
  have hQ : F.map ((QC X).homologyπ n) ≫ F.map qCap = F.map qCycle ≫ πQ := by
    unfold πQ
    erw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f => F.map f) (TopCat.singularCap_homologyπ X ℚ
      (λ_ Q₀).inv (λ_ Q₀).hom p q n h b)
  have hNaturalR : (ZC X).homologyπ n ≫ homologyMap (cc X) n ≫ (restrictionHomologyIso (QC X) n).hom =
      cyclesMap (cc X) n ≫ (restrictionCyclesIso (QC X) n).hom ≫ F.map ((QC X).homologyπ n) :=
    (homologyπ_naturality_assoc (cc X) n _).trans
      (congrArg (cyclesMap (cc X) n ≫ ·) (restrictionCyclesIso_homologyπ (QC X) n))
  have hR : (ZC X).homologyπ n ≫ homologyMap (cc X) n ≫ (restrictionHomologyIso (QC X) n).hom ≫ F.map qCap =
      cyclesMap (cc X) n ≫ (restrictionCyclesIso (QC X) n).hom ≫ F.map qCycle ≫ πQ := by
    let i := (ZC X).homologyπ n
    let g := homologyMap (cc X) n
    let j := (restrictionHomologyIso (QC X) n).hom
    let k := cyclesMap (cc X) n
    let l := (restrictionCyclesIso (QC X) n).hom
    let m := F.map ((QC X).homologyπ n)
    let v := F.map qCap
    have hLeft : (i ≫ g ≫ j) ≫ v = i ≫ g ≫ j ≫ v :=
      (Category.assoc i (g ≫ j) v).trans (congrArg (i ≫ ·) (Category.assoc g j v))
    have hRight : (k ≫ l ≫ m) ≫ v = k ≫ l ≫ m ≫ v :=
      (Category.assoc k (l ≫ m) v).trans (congrArg (k ≫ ·) (Category.assoc l m v))
    exact hLeft.symm.trans ((congrArg (· ≫ v) hNaturalR).trans
      (hRight.trans (congrArg (k ≫ ·) (congrArg (l ≫ ·) hQ))))
  exact (cancel_epi ((ZC X).homologyπ n)).mp
    (hL.trans ((capCycle_restriction_assoc X p q n h b πQ).trans hR.symm))

/-- Capping with a rational class commutes with restriction of both
the rational cocycle and the resulting capped class. -/
theorem cap_cohomologyRestriction (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology Q₀ ℚ Q₀ p) :
    cz X p q n h ((PLaplaceGenus.singularRationalCohomologyIso X p).hom a) ≫
        (singularRationalCoefficientHomologyIso Q₀ X q).inv =
      homologyMap (cc X) n ≫ (restrictionHomologyIso (QC X) n).hom ≫
        F.map (cq X p q n h a) := by
  obtain ⟨b,rfl⟩ := moduleCat_homologyπ_surjective (QQ X) p a
  have hZ := (homologyπ_cocycleRestriction X p b).symm
  exact (congrArg (fun c => cz X p q n h c ≫ (singularRationalCoefficientHomologyIso Q₀ X q).inv)
    hZ).trans (cap_cocycleRestriction X p q n h b)

end PLaplaceGenus.RationalCochains

namespace PLaplaceGenus

open RationalCochains

/-- An isomorphism for the actual compact-support duality map of a compact
manifold gives injectivity of capping with its canonical rational class. -/
theorem injective_rationalCap_of_compactSupportDuality
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n)
    (p q : ℕ) (h : p + q = n) (hD : IsIso (o.dualityMap hn QZ p q h)) :
    Function.Injective ((TopCat.of M).singularCapLinearMap ℚ h (rationalFundamentalClass o hn)) := by
  let X := TopCat.of M
  have hZ := injective_capFundamentalClass_of_compactSupportDuality o hn QZ p q h
    ((ConcreteCategory.isIso_iff_bijective _).mp hD).1
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (singularRationalCohomologyIso X p).hom).1
  apply hZ
  apply (ConcreteCategory.bijective_of_isIso (singularRationalCoefficientHomologyIso Q₀ X q).inv).1
  let z := o.fundamentalClass hn
  let c₀ := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map rationalCoefficientCast).app
    (TopCat.toSSet.obj X)
  let c₁ := (singularRationalCoefficientChainIso Q₀ X).inv
  let j := (restrictionHomologyIso (QC X) n).hom
  have hμ : (homologyMap (cc X) n ≫ j) z = rationalFundamentalClass o hn := by
    have he : homologyMap (cc X) n = homologyMap c₀ n ≫ homologyMap c₁ n :=
      homologyMap_comp c₀ c₁ n
    have hp := ConcreteCategory.congr_hom he z
    exact congrArg (fun x => j x) hp
  have hRead (v : X.singularCohomology Q₀ ℚ Q₀ p) :
      (singularRationalCoefficientHomologyIso Q₀ X q).inv
        (cz X p q n h ((singularRationalCohomologyIso X p).hom v) z) =
      X.singularCapLinearMap ℚ h (rationalFundamentalClass o hn) v := by
    have hv := ConcreteCategory.congr_hom (cap_cohomologyRestriction X p q n h v) z
    change (singularRationalCoefficientHomologyIso Q₀ X q).inv
      (cz X p q n h ((singularRationalCohomologyIso X p).hom v) z) =
        cq X p q n h v ((homologyMap (cc X) n ≫ j) z) at hv
    erw [hμ] at hv
    exact hv
  exact (hRead a).trans (hab.trans (hRead b).symm)

end PLaplaceGenus

#print axioms PLaplaceGenus.injective_rationalCap_of_compactSupportDuality

#print axioms PLaplaceGenus.RationalCochains.cap_cohomologyRestriction
