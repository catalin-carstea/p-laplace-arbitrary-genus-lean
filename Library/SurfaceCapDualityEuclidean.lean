import TauCeti.AlgebraicTopology.Cohomology.Cap.Euclidean
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Basic

noncomputable section

open Set CategoryTheory MonoidalCategory TopologicalSpace AlgebraicTopology Module TauCeti
open scoped BigOperators

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace PLaplaceGenus

/-- Compact-support duality on Euclidean space, with the actual orientation
class. A singleton compact support computes compact-support cohomology. -/
theorem bijective_euclideanCompactSupportDuality
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (o : HomologicalOrientation E E n) (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n) (y : E) :
    Function.Bijective (o.dualityMap hn L p q h) := by
  let K : Compacts (TopCat.of E) := {y}
  let j := TopCat.compactSupportCohomologyι
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) (X := TopCat.of E) p K
  have : IsIso j := TopCat.isIso_compactSupportCohomologyι_singleton (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L y p
  have hj := ConcreteCategory.bijective_of_isIso j
  have hcap := o.bijective_singularCap_fundamentalClassOn_of_starConvex hn L
    (K := ({y} : Set E)) isCompact_singleton
    ((convex_singleton y).starConvex (mem_singleton y)) (mem_singleton y) p q h
  have hcap' : Function.Bijective (o.capFundamentalClassOn hn L K.isCompact p q h) := by
    exact hcap
  apply (Function.Bijective.of_comp_iff _ hj).mp
  have hcomp : (⇑(o.dualityMap hn L p q h) ∘ ⇑j) =
      ⇑(o.capFundamentalClassOn hn L K.isCompact p q h) := by
    funext a
    exact ConcreteCategory.congr_hom (o.compactSupportCohomologyι_dualityMap hn L p q h K) a
  rwa [hcomp]

/-- The local duality isomorphism on Euclidean space. -/
theorem isIso_euclideanCompactSupportDuality
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (o : HomologicalOrientation E E n) (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n) :
    IsIso (o.dualityMap hn L p q h) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_euclideanCompactSupportDuality o hn L p q h 0)

/-- On a compact space, injectivity of compact-support duality gives
injectivity of ordinary capping with the same fundamental class. -/
theorem injective_capFundamentalClass_of_compactSupportDuality
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n)
    (hD : Function.Injective (o.dualityMap hn L p q h)) :
    Function.Injective (fun α : (TopCat.of M).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p =>
      (((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h α).hom
        (o.fundamentalClass hn))) := by
  let e := TopCat.compactSupportCohomologyIsoOfCompactSpace
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) (X := TopCat.of M) p
  have he := (ConcreteCategory.bijective_of_isIso e.inv).1
  intro a b hab
  apply he
  apply hD
  exact (o.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv hn L p q h a).trans
    (hab.trans (o.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv hn L p q h b).symm)

end PLaplaceGenus

#print axioms PLaplaceGenus.isIso_euclideanCompactSupportDuality
#print axioms PLaplaceGenus.injective_capFundamentalClass_of_compactSupportDuality
