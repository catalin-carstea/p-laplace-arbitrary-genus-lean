import SurfaceCapDualityEuclidean

noncomputable section

set_option maxHeartbeats 1000000

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)

/-- Extension by zero along a homeomorphism is invertible. -/
theorem isIso_compactSupportCohomologyExtend_homeomorph {X Y : TopCat.{v}}
    [T2Space X] [T2Space Y] (e : X ≃ₜ Y) (n : ℕ) :
    IsIso (TopCat.compactSupportCohomologyExtend (R := R) (k := k) (M := M)
      (f := (TopCat.isoOfHomeo e).hom) (show IsOpenEmbedding ((TopCat.isoOfHomeo e).hom) from
        e.isOpenEmbedding) n) := by
  let i := TopCat.isoOfHomeo e
  have hf : IsOpenEmbedding i.hom := e.isOpenEmbedding
  have hg : IsOpenEmbedding i.inv := e.symm.isOpenEmbedding
  refine ⟨⟨TopCat.compactSupportCohomologyExtend hg n,?_ ,?_⟩⟩
  · have hfg : IsOpenEmbedding (i.hom ≫ i.inv) := hg.comp hf
    rw [← TopCat.compactSupportCohomologyExtend_comp hf hg n hfg,
      TopCat.compactSupportCohomologyExtend_congr i.hom_inv_id hfg
        (by simpa using (IsOpenEmbedding.id : IsOpenEmbedding (id : X → X))),
      TopCat.compactSupportCohomologyExtend_id]
  · have hgf : IsOpenEmbedding (i.inv ≫ i.hom) := hf.comp hg
    rw [← TopCat.compactSupportCohomologyExtend_comp hg hf n hgf,
      TopCat.compactSupportCohomologyExtend_congr i.inv_hom_id hgf
        (by simpa using (IsOpenEmbedding.id : IsOpenEmbedding (id : Y → Y))),
      TopCat.compactSupportCohomologyExtend_id]

/-- Euclidean compact-support duality transfers to a homeomorphic
piece with its given orientation. -/
theorem isIso_compactSupportDuality_of_homeomorph_euclidean
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n) (e : E ≃ₜ M) :
    IsIso (o.dualityMap hn L p q h) := by
  let j : C(E,M) := ⟨e,e.continuous⟩
  have hj : IsOpenEmbedding j := e.isOpenEmbedding
  have hD := isIso_euclideanCompactSupportDuality (o.comap hj) hn L p q h
  let f := TopCat.compactSupportCohomologyExtend
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) (f := TopCat.ofHom j) hj p
  have : IsIso f := isIso_compactSupportCohomologyExtend_homeomorph
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (X := TopCat.of E) (Y := TopCat.of M) e p
  have : IsIso (TopCat.ofHom j) := by
    change IsIso (TopCat.isoOfHomeo (X := TopCat.of E) (Y := TopCat.of M) e).hom
    infer_instance
  have : IsIso (f ≫ o.dualityMap hn L p q h) := by
    rw [show f ≫ o.dualityMap hn L p q h =
      (o.comap hj).dualityMap hn L p q h ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom j)
      from o.compactSupportCohomologyExtend_dualityMap hn L hj p q h]
    infer_instance
  exact IsIso.of_isIso_comp_left f _

end PLaplaceGenus

#print axioms PLaplaceGenus.isIso_compactSupportDuality_of_homeomorph_euclidean
