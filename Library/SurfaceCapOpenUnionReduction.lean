import SurfaceCapDualityTransport
import CompactSupportDualityVanishing

noncomputable section

set_option maxHeartbeats 1200000

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

private abbrev UnionX (M : Type) [TopologicalSpace M] := TopCat.of M

private def openInBigger {M : Type} [TopologicalSpace M]
    (W Y : Opens (UnionX M)) : Opens (UnionX W) :=
  Opens.comap (ContinuousMap.subtypeVal (W : Set M)) Y

private def openInBiggerHomeomorph {M : Type} [TopologicalSpace M]
    {W Y : Opens (UnionX M)} (h : Y ≤ W) : Y ≃ₜ openInBigger W Y where
  toFun y := ⟨⟨y.val,h y.property⟩,y.property⟩
  invFun y := ⟨y.val.val,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem openInBigger_sup_eq_top {M : Type} [TopologicalSpace M]
    (U V : Opens (UnionX M)) :
    openInBigger (U ⊔ V) U ⊔ openInBigger (U ⊔ V) V = ⊤ := by
  apply top_unique
  intro x _
  exact x.property

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ)

local instance {X : TopCat.{0}} [ChartedSpace E X] (W : Opens X) :
    ChartedSpace E ((Opens.toTopCat X).obj W) := Opens.instChartedSpace (H := E) W

private theorem openDuality_nested (W Y : Opens (UnionX M)) (hYW : Y ≤ W)
    (p q : ℕ) (h : p + q = n) :
    IsIso (openCompactSupportDuality (o.comap W.isOpenEmbedding)
      hn L p q h (openInBigger W Y)) ↔
      IsIso (openCompactSupportDuality o hn L p q h Y) := by
  let e := openInBiggerHomeomorph hYW
  let oWY := (o.comap W.isOpenEmbedding).comap (openInBigger W Y).isOpenEmbedding
  have he : oWY.comap e.isOpenEmbedding = o.comap Y.isOpenEmbedding := by
    dsimp only [oWY]
    erw [HomologicalOrientation.comap_comap,HomologicalOrientation.comap_comap]
    apply o.comap_congr
    rfl
  have hi := (isIso_compactSupportDuality_iff_homeomorph oWY hn L p q h e).symm
  erw [he] at hi
  exact hi

private abbrev UnionIntegral := ModuleCat.of ℤ (ULift.{0} ℤ)

private theorem isZero_openCohomology_nested (W Y : Opens (UnionX M)) (hYW : Y ≤ W)
    (p : ℕ) :
    IsZero ((UnionX (openInBigger W Y)).compactSupportCohomology UnionIntegral ℤ L p) ↔
      IsZero ((UnionX Y).compactSupportCohomology UnionIntegral ℤ L p) := by
  let e := openInBiggerHomeomorph hYW
  let f : UnionX Y ⟶ UnionX (openInBigger W Y) :=
    TopCat.ofHom (e : C(Y,openInBigger W Y))
  let m := TopCat.compactSupportCohomologyExtend
    (R := UnionIntegral) (k := ℤ) (M := L) (f := f) e.isOpenEmbedding p
  have : IsIso m := isIso_compactSupportCohomologyExtend_homeomorph UnionIntegral ℤ L
    (X := UnionX Y) (Y := UnionX (openInBigger W Y)) e p
  let i := asIso m
  exact ⟨fun h => h.of_iso i, fun h => h.of_iso i.symm⟩

/-- A pair of opens in a manifold becomes a full cover on their union.
The duality maps on the pieces use the original orientation restricted
to those pieces, and the cohomology groups use the same supports. -/
theorem openUnion_duality_and_vanishing
    (U V : Opens (UnionX M))
    (hGlue : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
      (a : HomologicalOrientation N E n) (A B : Opens (UnionX N)), A ⊔ B = ⊤ →
      (∀ Y ∈ ({A,B,A ⊓ B} : Set (Opens (UnionX N))),
        (∀ p q (h : p + q = n), IsIso (openCompactSupportDuality a hn L p q h Y)) ∧
        (∀ p > n, IsZero ((UnionX Y).compactSupportCohomology UnionIntegral ℤ L p))) →
      (∀ p q (h : p + q = n), IsIso (a.dualityMap hn L p q h)) ∧
      (∀ p > n, IsZero ((UnionX N).compactSupportCohomology UnionIntegral ℤ L p)))
    (hLocal : ∀ Y ∈ ({U,V,U ⊓ V} : Set (Opens (UnionX M))),
      (∀ p q (h : p + q = n), IsIso (openCompactSupportDuality o hn L p q h Y)) ∧
      (∀ p > n, IsZero ((UnionX Y).compactSupportCohomology UnionIntegral ℤ L p))) :
    (∀ p q (h : p + q = n), IsIso (openCompactSupportDuality o hn L p q h (U ⊔ V))) ∧
    (∀ p > n, IsZero ((UnionX (U ⊔ V : Opens (UnionX M))).compactSupportCohomology UnionIntegral ℤ L p)) := by
  let W := U ⊔ V
  let A := openInBigger W U
  let B := openInBigger W V
  have restrict (Y : Opens (UnionX M)) (hY : Y ∈ ({U,V,U ⊓ V} : Set (Opens (UnionX M))))
      (hYW : Y ≤ W) :
      (∀ p q (h : p + q = n), IsIso (openCompactSupportDuality
        (o.comap W.isOpenEmbedding) hn L p q h (openInBigger W Y))) ∧
      (∀ p > n, IsZero ((UnionX (openInBigger W Y)).compactSupportCohomology UnionIntegral ℤ L p)) :=
    ⟨fun p q h => (openDuality_nested o hn L W Y hYW p q h).mpr ((hLocal Y hY).1 p q h),
      fun p hp => (isZero_openCohomology_nested L W Y hYW p).mpr ((hLocal Y hY).2 p hp)⟩
  refine hGlue (o.comap W.isOpenEmbedding) A B (openInBigger_sup_eq_top U V) ?_
  intro Y hY
  rcases Set.mem_insert_iff.mp hY with rfl | hY
  · exact restrict U (by simp) le_sup_left
  rcases Set.mem_insert_iff.mp hY with rfl | hY
  · exact restrict V (by simp) le_sup_right
  rw [Set.mem_singleton_iff] at hY
  subst Y
  exact restrict (U ⊓ V) (by simp) (inf_le_left.trans le_sup_left)

end PLaplaceGenus

#print axioms PLaplaceGenus.openUnion_duality_and_vanishing
