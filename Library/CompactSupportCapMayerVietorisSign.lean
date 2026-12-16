import CapFundamentalClassMayerVietoris
import CompactSupportMayerVietorisReadout
import SurfaceCapDualityLocalToGlobal

noncomputable section

set_option maxHeartbeats 1600000

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti
open PLaplaceGenus.CompactSupportDualityMV

namespace PLaplaceGenus

private abbrev SignZ := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev SignX (M : Type) [TopologicalSpace M] := TopCat.of M

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ) (U V : Opens (SignX M)) (hUV : U ⊔ V = ⊤)

local instance (W : Opens (SignX M)) : ChartedSpace E ((Opens.toTopCat (SignX M)).obj W) :=
  Opens.instChartedSpace (H := E) W

private theorem supportIntersection_preimage (i : CompactSupportPair U V) :
    Subtype.val ⁻¹' (CompactSupportMV.S U V i ∩ CompactSupportMV.T U V i) =
      (compactSupportIntersection U V i : Set (U ⊓ V : Opens (SignX M))) := by
  rw [← compactOpenImage_compactSupportIntersection U V i]
  exact Subtype.val_injective.preimage_image _

private theorem interReadout_eq_preimage (i : CompactSupportPair U V) (p : ℕ) :
    CompactSupportMV.interReadout SignZ ℤ L U V p i =
      TopPair.singularCohomologyMap (relativePreimageEmbedding (U ⊓ V)
        (CompactSupportMV.S U V i ∩ CompactSupportMV.T U V i) (compactSupportIntersection U V i)
        (supportIntersection_preimage U V i)) p := by
  unfold CompactSupportMV.interReadout CompactSupportMV.excision
    CompactSupportMV.restrictSupport TopCat.singularCohomologyComplRestrict
  erw [TopCat.singularCohomologyComplCompactsMapIso_hom, ← TopPair.singularCohomologyMap_comp]
  rfl

private abbrev unionSupportCohomology (p : ℕ) (i : CompactSupportPair U V) :=
  ((SignX M).compactSupportCohomologyDiagram SignZ ℤ L p).obj (compactSupportUnion U V i)

private abbrev unionSupportι (p : ℕ) (i : CompactSupportPair U V) :
    unionSupportCohomology L U V p i ⟶ (SignX M).compactSupportCohomology SignZ ℤ L p :=
  TopCat.compactSupportCohomologyι (R := SignZ) (k := ℤ) (M := L)
    (X := SignX M) p (compactSupportUnion U V i)

private abbrev intersectionSupportι (q : ℕ) (i : CompactSupportPair U V) :=
  TopCat.compactSupportCohomologyι (R := SignZ) (k := ℤ) (M := L)
    (X := Y (U ⊓ V)) q (compactSupportIntersection U V i)

include hUV in
private theorem exists_union_support_stage
    {p : ℕ} (x : (SignX M).compactSupportCohomology SignZ ℤ L p) :
    ∃ (i : CompactSupportPair U V)
      (a : unionSupportCohomology L U V p i),
      unionSupportι L U V p i a = x := by
  obtain ⟨K,_,a,ha⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
  have hy : (K : Set (SignX M)) ⊆ (U : Set (SignX M)) ∪ V := by
    change (K : Set (SignX M)) ⊆ ((U ⊔ V : Opens (SignX M)) : Set (SignX M))
    rw [hUV]
    exact subset_univ _
  obtain ⟨S,T,hS,hT,hSU,hTV,hK⟩ := K.isCompact.binary_compact_cover U.isOpen V.isOpen hy
  obtain ⟨s,hs⟩ := exists_compactOpenImage_eq U ⟨S,hS⟩ hSU
  obtain ⟨t,ht⟩ := exists_compactOpenImage_eq V ⟨T,hT⟩ hTV
  let i : CompactSupportPair U V := ⟨s,t⟩
  have hUnion : K = compactSupportUnion U V i := by
    apply Compacts.ext
    change (K : Set (SignX M)) = (compactOpenImage U s : Set (SignX M)) ∪ compactOpenImage V t
    rw [hs,ht]
    exact hK
  subst K
  exact ⟨i,a,ha⟩

private theorem cap_connecting_on_support_stage
    (p q : ℕ) (h : p + (q + 1) = n) (i : CompactSupportPair U V)
    (a : unionSupportCohomology L U V p i) :
    let x := unionSupportι L U V p i a
    homConnecting L U V hUV (q + 1) q rfl (o.dualityMap hn L p (q + 1) h x) =
      ((-1 : ℤ) ^ (p + 1)) •
        openCompactSupportDuality o hn L (p + 1) q (by omega) (U ⊓ V)
          (coConnecting L U V hUV p (p + 1) rfl x) := by
  dsimp only
  have hop := (o.comap (U ⊓ V).isOpenEmbedding).compactSupportCohomologyι_dualityMap
    hn L (p + 1) q (by omega) (compactSupportIntersection U V i)
  have hin := o.compactSupportCohomologyι_dualityMap hn L p (q + 1) h (compactSupportUnion U V i)
  have hConn := CompactSupportMV.connecting_readout SignZ ℤ L U V hUV p (p + 1) rfl i
  have hS' := (compactOpenImage U i.left).isCompact
  have hT' := (compactOpenImage V i.right).isCompact
  have hSU' := compactOpenImage_subset U i.left
  have hTV' := compactOpenImage_subset V i.right
  have hStage := capFundamentalClassOn_mayerVietorisδ o hn L U V hUV
    (CompactSupportMV.S U V i) (CompactSupportMV.T U V i)
    hS' hT' hSU' hTV' p q h a (compactSupportIntersection U V i)
    (supportIntersection_preimage U V i) (compactSupportIntersection U V i).isCompact
  have hin' := ConcreteCategory.congr_hom hin a
  change o.dualityMap hn L p (q + 1) h (unionSupportι L U V p i a) =
    o.capFundamentalClassOn hn L (hS'.union hT') p (q + 1) h a at hin'
  have hConn' := ConcreteCategory.congr_hom hConn a
  change coConnecting L U V hUV p (p + 1) rfl
    (unionSupportι L U V p i a) =
      intersectionSupportι L U V (p + 1) i
        (CompactSupportMV.interReadout SignZ ℤ L U V (p + 1) i
          (CompactSupportMV.δ SignZ ℤ L U V p (p + 1) rfl i a)) at hConn'
  erw [interReadout_eq_preimage L U V i] at hConn'
  let xA := TopPair.singularCohomologyMap (R := SignZ) (k := ℤ) (M := L) (relativePreimageEmbedding (U ⊓ V)
    (CompactSupportMV.S U V i ∩ CompactSupportMV.T U V i) (compactSupportIntersection U V i)
    (supportIntersection_preimage U V i)) (p + 1)
    (CompactSupportMV.δ SignZ ℤ L U V p (p + 1) rfl i a)
  have hOut := ConcreteCategory.congr_hom hop xA
  change openCompactSupportDuality o hn L (p + 1) q (by omega) (U ⊓ V)
    (intersectionSupportι L U V (p + 1) i xA) =
      (o.comap (U ⊓ V).isOpenEmbedding).capFundamentalClassOn hn L
        (compactSupportIntersection U V i).isCompact (p + 1) q (by omega) xA at hOut
  erw [hin', hConn', hOut]
  exact hStage


/-- The connecting square for compactly supported cohomology and
homology follows by evaluating at every compact support pair. -/
theorem compactSupportCapMayerVietorisConnecting_compatible
    (p q : ℕ) (h : p + (q + 1) = n)
    (x : (SignX M).compactSupportCohomology SignZ ℤ L p) :
    homConnecting L U V hUV (q + 1) q rfl (o.dualityMap hn L p (q + 1) h x) =
      ((-1 : ℤ) ^ (p + 1)) •
        openCompactSupportDuality o hn L (p + 1) q (by omega) (U ⊓ V)
          (coConnecting L U V hUV p (p + 1) rfl x) := by
  obtain ⟨i,a,rfl⟩ := exists_union_support_stage L U V hUV x
  exact cap_connecting_on_support_stage o hn L U V hUV p q h i a

private theorem negOnePow_zsmul_twice {G : Type*} [AddCommGroup G] (k : ℕ) (x : G) :
    (-1 : ℤ) ^ k • ((-1 : ℤ) ^ k • x) = x := by
  rw [← mul_zsmul, ← mul_pow]
  simp

/-- Signed compatibility for every oriented manifold, with the actual
compact-support and homological connecting maps. -/
theorem compactSupportCapConnectingCompatible (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) : CompactSupportCapConnectingCompatible hn L := by
  intro N _ _ _ a A B hAB p q h x
  have hh := compactSupportCapMayerVietorisConnecting_compatible a hn L A B hAB p q h x
  change ((↑((-1 : ℤˣ) ^ (p + 1)) : ℤ) • _ : (H L q).obj (Y (A ⊓ B))) =
    openCompactSupportDuality a hn L (p + 1) q (by omega) (A ⊓ B)
      (coConnecting L A B hAB p (p + 1) rfl x)
  rw [Units.val_pow_eq_pow_val]
  change ((-1 : ℤ) ^ (p + 1)) •
    homConnecting L A B hAB (q + 1) q rfl (a.dualityMap hn L p (q + 1) h x) = _
  erw [hh]
  exact negOnePow_zsmul_twice _ _

/-- Poincaré duality by the actual compact-support cap map. -/
theorem isIso_compactSupportCapDuality
    (p q : ℕ) (h : p + q = n) : IsIso (o.dualityMap hn L p q h) :=
  (compactSupport_duality_and_vanishing_of_signedConnecting hn L
    (compactSupportCapConnectingCompatible hn L) o).1 p q h

end PLaplaceGenus

#print axioms PLaplaceGenus.compactSupportCapMayerVietorisConnecting_compatible

#print axioms PLaplaceGenus.isIso_compactSupportCapDuality
