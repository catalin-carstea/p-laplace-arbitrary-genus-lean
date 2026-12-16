import SurfaceCapDualityHomeomorph
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
import TauCeti.AlgebraicTopology.Singular.DirectedUnion

noncomputable section

set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

open CategoryTheory Limits Set TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = n)

private abbrev X := TopCat.of M

local instance (U : Opens (X (M := M))) : ChartedSpace E ((Opens.toTopCat (X (M := M))).obj U) :=
  Opens.instChartedSpace (H := E) U

/-- Compact-support duality in the restricted atlas and pulled-back orientation on an open. -/
abbrev openCompactSupportDuality (U : Opens (X (M := M))) :=
  (o.comap U.isOpenEmbedding).dualityMap hn L p q h

/-- The duality map of a directed union is invertible when all actual
pulled-back duality maps are invertible. -/
theorem isIso_compactSupportDuality_of_directedOpenCover
    {J : Type} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    {U : J → Opens (X (M := M))} (hU : Monotone U) (hCover : ⨆ j, U j = ⊤)
    (hLocal : ∀ j, IsIso (openCompactSupportDuality o hn L p q h (U j))) :
    IsIso (o.dualityMap hn L p q h) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L
  let F := hU.functor ⋙ TopCat.compactSupportCohomologyOpens
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (X (M := M)) p
  let G := (hU.functor ⋙ Opens.toTopCat (X (M := M))) ⋙ H
  let c : Cocone (hU.functor ⋙ Opens.toTopCat (X (M := M))) :=
    { pt := X
      ι := { app := fun j => Opens.inclusion' (U j)
             naturality := fun i j f => by
               change (Opens.toTopCat X).map (hU.functor.map f) ≫
                 Opens.inclusion' (U j) = Opens.inclusion' (U i) ≫ 𝟙 X
               rw [Category.comp_id]
               exact Opens.toTopCat_map_comp_inclusion' (hU.functor.map f) } }
  let e : F ≅ G := NatIso.ofComponents
    (fun j => @asIso _ _ _ _ (openCompactSupportDuality o hn L p q h (U j)) (hLocal j))
    (fun {i j} f => by

      have hg := Opens.isOpenEmbedding_toTopCat_map (hU.functor.map f)
      have hcomp : (o.comap (U j).isOpenEmbedding).comap hg = o.comap (U i).isOpenEmbedding := by
        rw [o.comap_comap]
        apply o.comap_congr _ _
        exact congrArg (fun z : (Opens.toTopCat (X (M := M))).obj (U i) ⟶ X => (z : U i → M))
          (Opens.toTopCat_map_comp_inclusion' (hU.functor.map f))
      have he := (o.comap (U j).isOpenEmbedding).compactSupportCohomologyExtend_dualityMap
        hn L hg p q h
      rw [hcomp] at he
      exact he)
  let cF : Cocone F := (TopCat.compactSupportCohomologyOpensCocone
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L X p).whisker hU.functor
  let cG : Cocone G := H.mapCocone c
  have hcF : IsColimit cF := TopCat.isColimitCompactSupportCohomologyOpensCocone
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) hU hCover p
  have hcG : IsColimit cG := by
    apply isColimitMapCoconeSingularHomology L q c (fun j => (U j).isOpenEmbedding.isEmbedding)
    intro K hK
    obtain ⟨j, hj⟩ := Compacts.exists_subset_of_iSup_eq_top hU.directed_le hCover ⟨K,hK⟩
    exact ⟨j, fun x hx => ⟨⟨x,hj hx⟩,rfl⟩⟩
  let cG' := (Cocone.precompose e.hom).obj cG
  have hcG' : IsColimit cG' := (IsColimit.precomposeHomEquiv e cG).symm hcG
  let d := hcF.coconePointUniqueUpToIso hcG'
  have hd : d.hom = o.dualityMap hn L p q h := by
    apply hcF.hom_ext
    intro j
    change cF.ι.app j ≫ (hcF.coconePointUniqueUpToIso hcG').hom = _
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom hcF hcG']
    exact (o.compactSupportCohomologyExtend_dualityMap hn L (U j).isOpenEmbedding p q h).symm
  exact hd ▸ (Iso.isIso_hom d)

end PLaplaceGenus

#print axioms PLaplaceGenus.isIso_compactSupportDuality_of_directedOpenCover
