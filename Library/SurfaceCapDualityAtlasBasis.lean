import SurfaceCapDualityVanishingBasis
import SurfaceCapDualityEmpty
import SurfaceCapDualityTransport

noncomputable section

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ)

private abbrev AtlasX := TopCat.of M
private abbrev AtlasZ := ModuleCat.of ℤ (ULift.{0} ℤ)

local instance (U : Opens (AtlasX (M := M))) : ChartedSpace E ((Opens.toTopCat (AtlasX (M := M))).obj U) :=
  Opens.instChartedSpace (H := E) U

omit [T2Space M] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- All opens admitting an open embedding in the coordinate model form
an intersection-stable basis of the given atlas. -/
theorem chartedSpace_openEmbedding_basis :
    Opens.IsBasis {U : Opens (AtlasX (M := M)) | ∃ f : C(U,E), IsOpenEmbedding f} ∧
      InfClosed {U : Opens (AtlasX (M := M)) | ∃ f : C(U,E), IsOpenEmbedding f} := by
  let B : Set (Opens (AtlasX (M := M))) := {U | ∃ f : C(U,E), IsOpenEmbedding f}
  have down {U V : Opens (AtlasX (M := M))} (hUV : U ≤ V) (hV : V ∈ B) : U ∈ B := by
    obtain ⟨f,hf⟩ := hV
    let i := (Opens.toTopCat (AtlasX (M := M))).map (homOfLE hUV)
    exact ⟨f.comp i.hom, hf.comp (Opens.isOpenEmbedding_toTopCat_map (homOfLE hUV))⟩
  refine ⟨Opens.isBasis_iff_nbhd.mpr ?_, fun _ hU _ _ => down inf_le_left hU⟩
  intro U x hx
  let f := chartAt E x
  let V : Opens (AtlasX (M := M)) := ⟨f.source,f.open_source⟩
  let j : C(V,E) := ⟨fun y => (f.toHomeomorphSourceTarget y).val,
    continuous_subtype_val.comp f.toHomeomorphSourceTarget.continuous⟩
  have hj : IsOpenEmbedding j :=
    f.open_target.isOpenEmbedding_subtypeVal.comp f.toHomeomorphSourceTarget.isOpenEmbedding
  exact ⟨U ⊓ V, down inf_le_right ⟨j,hj⟩, ⟨hx,mem_chart_source E x⟩, inf_le_left⟩

/-- Propagate duality and degree vanishing from the open subsets of the
coordinate model to the whole oriented manifold. -/
theorem compactSupport_duality_and_vanishing_of_model_opens
    (hModel : ∀ W : Opens E, ∀ a : HomologicalOrientation W E n,
      (∀ p q (h : p + q = n), IsIso (a.dualityMap hn L p q h)) ∧
        (∀ p > n, IsZero ((TopCat.of W).compactSupportCohomology AtlasZ ℤ L p)))
    (hGlue : ∀ U V, HasOpenCapDualityAndVanishing o hn L U →
      HasOpenCapDualityAndVanishing o hn L V → HasOpenCapDualityAndVanishing o hn L (U ⊓ V) →
      HasOpenCapDualityAndVanishing o hn L (U ⊔ V)) :
    (∀ p q (h : p + q = n), IsIso (o.dualityMap hn L p q h)) ∧
      (∀ p > n, IsZero ((AtlasX (M := M)).compactSupportCohomology AtlasZ ℤ L p)) := by
  let B : Set (Opens (AtlasX (M := M))) := {U | ∃ f : C(U,E), IsOpenEmbedding f}
  obtain ⟨hB,hI⟩ : Opens.IsBasis B ∧ InfClosed B := chartedSpace_openEmbedding_basis
  apply compactSupport_duality_and_vanishing_of_basis o hn L B hB hI _ _ hGlue
  · have : IsEmpty ((Opens.toTopCat (AtlasX (M := M))).obj ⊥) := ⟨fun x => x.property.elim⟩
    have : IsEmpty (⊥ : Opens (AtlasX (M := M))) := ⟨fun x => x.property.elim⟩
    exact ⟨fun p q h => isIso_compactSupportDuality_of_isEmpty
      (o.comap (⊥ : Opens (AtlasX (M := M))).isOpenEmbedding) hn L p q h,
      fun p _ => isZero_compactSupportCohomology_of_isEmpty L p⟩
  · intro U hU
    obtain ⟨j,hj⟩ := hU
    let W : Opens E := ⟨range j,hj.isOpen_range⟩
    let e : U ≃ₜ W := hj.isEmbedding.toHomeomorph
    let oU := o.comap U.isOpenEmbedding
    let oW := oU.comap e.symm.isOpenEmbedding
    refine ⟨fun p q h => (isIso_compactSupportDuality_iff_homeomorph oU hn L p q h e.symm).mp
      ((hModel W oW).1 p q h), fun p hp => ?_⟩
    let f := (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of W) e).hom
    let j := TopCat.compactSupportCohomologyExtend (R := AtlasZ) (k := ℤ) (M := L)
      (f := f) e.isOpenEmbedding p
    have : IsIso j := isIso_compactSupportCohomologyExtend_homeomorph AtlasZ ℤ L
      (X := TopCat.of U) (Y := TopCat.of W) e p
    exact ((hModel W oW).2 p hp).of_iso (asIso j)

end PLaplaceGenus

#print axioms PLaplaceGenus.chartedSpace_openEmbedding_basis

#print axioms PLaplaceGenus.compactSupport_duality_and_vanishing_of_model_opens
