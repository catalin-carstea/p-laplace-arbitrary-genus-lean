import SurfaceCapDualityDirectedUnion

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

/-- Compactly supported cohomology of the empty space is zero. -/
theorem isZero_compactSupportCohomology_of_isEmpty
    {M : Type} [TopologicalSpace M] [T2Space M] [IsEmpty M]
    (L : ModuleCat.{0} ℤ) (p : ℕ) :
    IsZero ((TopCat.of M).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
  let X := TopCat.of M
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have : (TopCat.toSSet.obj X).HasDimensionLT 0 :=
    (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun ⟨σ⟩ =>
      isEmptyElim (TopCat.toSSetObj₀Equiv σ)
  have hH : IsZero (X.singularCohomology R ℤ L p) :=
    (HomologicalComplex.homologyFunctor _ _ p).map_isZero
      ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map_isZero
        ((TopCat.toSSet.obj X).isZero_chainComplex R).op)
  exact hH.of_iso (TopCat.compactSupportCohomologyIsoOfCompactSpace
    (X := X) (R := R) (k := ℤ) (M := L) p)

/-- On an empty oriented manifold both sides of compact-support
duality vanish in every degree. -/
theorem isIso_compactSupportDuality_of_isEmpty
    {M E : Type} [TopologicalSpace M] [T2Space M] [IsEmpty M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n) :
    IsIso (o.dualityMap hn L p q h) := by
  let X := TopCat.of M
  have : (TopCat.toSSet.obj X).HasDimensionLT 0 :=
    (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun ⟨σ⟩ =>
      isEmptyElim (TopCat.toSSetObj₀Equiv σ)
  have hC := isZero_compactSupportCohomology_of_isEmpty (M := M) L p
  have hS := (HomologicalComplex.homologyFunctor _ _ q).map_isZero
    ((TopCat.toSSet.obj X).isZero_chainComplex L)
  exact hC.isIso hS _

end PLaplaceGenus

#print axioms PLaplaceGenus.isZero_compactSupportCohomology_of_isEmpty

#print axioms PLaplaceGenus.isIso_compactSupportDuality_of_isEmpty
