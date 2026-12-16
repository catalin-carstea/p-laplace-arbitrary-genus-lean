import SurfaceCapDualityHomeomorph

noncomputable section

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

/-- Compact-support duality with pulled-back orientation is invariant
under a homeomorphism. -/
theorem isIso_compactSupportDuality_iff_homeomorph
    {M M' E : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace M'] [T2Space M']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [ChartedSpace E M']
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n) (e : M' ≃ₜ M) :
    IsIso ((o.comap e.isOpenEmbedding).dualityMap hn L p q h) ↔
      IsIso (o.dualityMap hn L p q h) := by
  let j : C(M',M) := ⟨e,e.continuous⟩
  have hj : IsOpenEmbedding j := e.isOpenEmbedding
  let f := TopCat.compactSupportCohomologyExtend
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) (f := TopCat.ofHom j) hj p
  have : IsIso f := isIso_compactSupportCohomologyExtend_homeomorph
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (X := TopCat.of M') (Y := TopCat.of M) e p
  have : IsIso (TopCat.ofHom j) := by
    change IsIso (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) e).hom
    infer_instance
  let g := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom j)
  have hg : IsIso g := inferInstance
  have hnaturality : f ≫ o.dualityMap hn L p q h =
      (o.comap e.isOpenEmbedding).dualityMap hn L p q h ≫ g :=
    o.compactSupportCohomologyExtend_dualityMap hn L hj p q h
  constructor
  · intro hM'
    have hcomp : IsIso (f ≫ o.dualityMap hn L p q h) := by
      rw [hnaturality]
      exact IsIso.comp_isIso' hM' hg
    exact IsIso.of_isIso_comp_left f _
  · intro hM
    have hcomp : IsIso ((o.comap e.isOpenEmbedding).dualityMap hn L p q h ≫ g) := by
      rw [← hnaturality]
      exact IsIso.comp_isIso' inferInstance hM
    exact IsIso.of_isIso_comp_right _ g

end PLaplaceGenus

#print axioms PLaplaceGenus.isIso_compactSupportDuality_iff_homeomorph
