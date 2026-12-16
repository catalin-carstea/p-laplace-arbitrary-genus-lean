import SurfaceCapDualityAtlasBasis
import EuclideanOpenBoxBasisTransport
import SurfaceCapOpenUnionReduction
import SurfaceCapDualityMayerVietorisConditional

noncomputable section

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti
open PLaplaceGenus.CompactSupportDualityMV

namespace PLaplaceGenus

private abbrev PDZ := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev PDX (M : Type) [TopologicalSpace M] := TopCat.of M

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ)

local instance {X : TopCat.{0}} [ChartedSpace E X] (U : Opens X) :
    ChartedSpace E ((Opens.toTopCat X).obj U) := Opens.instChartedSpace (H := E) U

/-- The cap product intertwines the two connecting maps with the
degree sign from the Alexander–Whitney differential. -/
def CompactSupportCapConnectingCompatible : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (o : HomologicalOrientation M E n) (U V : Opens (PDX M)) (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + (q + 1) = n)
    (x : (PDX M).compactSupportCohomology PDZ ℤ L p),
    (((-1 : ℤˣ) ^ (p + 1) : ℤˣ) : ℤ) •
        homConnecting L U V hUV (q + 1) q rfl (o.dualityMap hn L p (q + 1) h x) =
      openCompactSupportDuality o hn L (p + 1) q (by omega) (U ⊓ V)
        (coConnecting L U V hUV p (p + 1) rfl x)

variable (hδ : CompactSupportCapConnectingCompatible hn L)

include hδ in
private theorem topCover
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (o : HomologicalOrientation M E n) (U V : Opens (PDX M)) (hUV : U ⊔ V = ⊤)
    (hLocal : ∀ Y ∈ ({U,V,U ⊓ V} : Set (Opens (PDX M))),
      HasOpenCapDualityAndVanishing o hn L Y) :
    (∀ p q (h : p + q = n), IsIso (o.dualityMap hn L p q h)) ∧
      (∀ p > n, IsZero ((PDX M).compactSupportCohomology PDZ ℤ L p)) := by
  have hU : U ∈ ({U,V,U ⊓ V} : Set (Opens (PDX M))) := by simp
  have hV : V ∈ ({U,V,U ⊓ V} : Set (Opens (PDX M))) := by simp
  have hI : U ⊓ V ∈ ({U,V,U ⊓ V} : Set (Opens (PDX M))) := by simp
  refine ⟨?_, fun p hp => isZero_compactSupportCohomology_of_binaryOpenCover U V hUV L p
    ((hLocal _ hU).2 p hp) ((hLocal _ hV).2 p hp) ((hLocal _ hI).2 (p + 1) (by omega))⟩
  intro p q h
  cases q with
  | zero =>
    exact isIso_dualityMap_of_openCover_zero o hn L U V hUV p h
      (fun Y hY => (hLocal Y hY).1 p 0 h) ((hLocal _ hI).2 (p + 1) (by omega))
  | succ q =>
    exact isIso_dualityMap_of_openCover_positive_of_signedConnecting o hn L U V hUV
      p q h ((-1 : ℤˣ) ^ (p+1)) (hδ o U V hUV p q h)
      (fun Y hY => (hLocal Y hY).1)

include hδ in
private theorem union_of_local
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (o : HomologicalOrientation M E n) (U V : Opens (PDX M))
    (hU : HasOpenCapDualityAndVanishing o hn L U)
    (hV : HasOpenCapDualityAndVanishing o hn L V)
    (hI : HasOpenCapDualityAndVanishing o hn L (U ⊓ V)) :
    HasOpenCapDualityAndVanishing o hn L (U ⊔ V) := by
  apply openUnion_duality_and_vanishing o hn L U V
  · exact fun a A B hAB hv => topCover hn L hδ a A B hAB hv
  · intro Y hY
    rcases Set.mem_insert_iff.1 hY with rfl | hY
    · exact hU
    rcases Set.mem_insert_iff.1 hY with rfl | hY
    · exact hV
    rwa [Set.mem_singleton_iff.mp hY]

private theorem empty_local {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (o : HomologicalOrientation M E n) : HasOpenCapDualityAndVanishing o hn L ⊥ := by
  have : IsEmpty (⊥ : Opens (PDX M)) := ⟨fun x => x.property.elim⟩
  have : IsEmpty ((Opens.toTopCat (PDX M)).obj ⊥) := ⟨fun x => x.property.elim⟩
  exact ⟨fun p q h => isIso_compactSupportDuality_of_isEmpty
    (o.comap (⊥ : Opens (PDX M)).isOpenEmbedding) hn L p q h,
    fun p _ => isZero_compactSupportCohomology_of_isEmpty L p⟩

private theorem homeo_model_local {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (o : HomologicalOrientation M E n) (U : Opens (PDX M)) (e : E ≃ₜ U) :
    HasOpenCapDualityAndVanishing o hn L U := by
  refine ⟨fun p q h => isIso_compactSupportDuality_of_homeomorph_euclidean
    (o.comap U.isOpenEmbedding) hn L p q h e, fun p hp => ?_⟩
  let f := (TopCat.isoOfHomeo (X := PDX E) (Y := PDX U) e).hom
  let j := TopCat.compactSupportCohomologyExtend (R := PDZ) (k := ℤ) (M := L)
    (f := f) e.isOpenEmbedding p
  have : IsIso j := isIso_compactSupportCohomologyExtend_homeomorph PDZ ℤ L
    (X := PDX E) (Y := PDX U) e p
  exact (isZero_compactSupportCohomology_euclidean_of_ne hn (ne_of_gt hp) L).of_iso
    (asIso j).symm

include hδ in
private theorem model_opens (W : Opens E) (a : HomologicalOrientation W E n) :
    (∀ p q (h : p + q = n), IsIso (a.dualityMap hn L p q h)) ∧
      (∀ p > n, IsZero ((PDX W).compactSupportCohomology PDZ ℤ L p)) := by
  obtain ⟨B,hB,hInf,hBox⟩ := exists_modelOpenBoxBasis W
  apply compactSupport_duality_and_vanishing_of_basis a hn L B hB hInf
    (empty_local hn L a) _ (union_of_local hn L hδ a)
  intro U hU
  rcases hBox U hU with rfl | he
  · exact empty_local hn L a
  · obtain ⟨e⟩ := he
    exact homeo_model_local hn L a U e

include hδ in
/-- Checked local-to-global route for cap duality on the actual
manifold. The only compatibility premise concerns the two actual
Mayer–Vietoris connecting maps. -/
theorem compactSupport_duality_and_vanishing_of_signedConnecting
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (o : HomologicalOrientation M E n) :
    (∀ p q (h : p + q = n), IsIso (o.dualityMap hn L p q h)) ∧
      (∀ p > n, IsZero ((PDX M).compactSupportCohomology PDZ ℤ L p)) :=
  compactSupport_duality_and_vanishing_of_model_opens o hn L
    (model_opens hn L hδ) (union_of_local hn L hδ o)

end PLaplaceGenus

#print axioms PLaplaceGenus.compactSupport_duality_and_vanishing_of_signedConnecting
