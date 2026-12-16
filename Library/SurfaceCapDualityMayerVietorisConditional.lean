import SurfaceCapDualityMayerVietorisMaps
import CompactSupportMayerVietorisUnionExact
import LinearMapFiveLemmaWithUnit

noncomputable section

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti Opens

namespace PLaplaceGenus.CompactSupportDualityMV

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ) (U V : Opens (X (M := M))) (hUV : U ⊔ V = ⊤)

private theorem dualityBiprod_isIso (p q : ℕ) (h : p + q = n)
    (hU : IsIso (openCompactSupportDuality o hn L p q h U))
    (hV : IsIso (openCompactSupportDuality o hn L p q h V)) :
    IsIso (dualityBiprod o hn L U V p q h) := by
  let i := @asIso _ _ _ _ (openCompactSupportDuality o hn L p q h U) hU
  let j := @asIso _ _ _ _ (openCompactSupportDuality o hn L p q h V) hV
  exact Iso.isIso_hom (biprod.mapIso i j)

/-- In positive complementary homological degree, the binary gluing
step follows from local cap isomorphisms and the outgoing signed
Mayer–Vietoris square. -/
theorem isIso_dualityMap_of_openCover_positive_of_signedConnecting
    (p q : ℕ) (h : p + (q + 1) = n)
    (u : ℤˣ)
    (hδ : ∀ a : X.compactSupportCohomology IntegralUnit ℤ L p,
      (u : ℤ) • homConnecting L U V hUV (q + 1) q rfl (o.dualityMap hn L p (q + 1) h a) =
        openCompactSupportDuality o hn L (p + 1) q (by omega) (U ⊓ V)
          (coConnecting L U V hUV p (p + 1) rfl a))
    (hLocal : ∀ W ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))), ∀ p' q' (h' : p' + q' = n),
      IsIso (openCompactSupportDuality o hn L p' q' h' W)) :
    IsIso (o.dualityMap hn L p (q + 1) h) := by
  let h' : (p + 1) + q = n := by omega
  have hsets : (U : Set M) ∪ V = Set.univ :=
    congrArg (fun W : Opens (X (M := M)) => (W : Set M)) hUV
  have hU : U ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))) := by simp
  have hV : V ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))) := by simp
  have hW : U ⊓ V ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))) := by simp
  have co₁ := TopCat.compactSupportCohomologyMayerVietoris_exact₂ IntegralUnit ℤ L U V hUV p
  have co₂ := compactSupportMayerVietoris_exact_at_union IntegralUnit ℤ L U V hUV p (p + 1) rfl
  have co₃ := compactSupportMayerVietoris_exact_at_intersection IntegralUnit ℤ L U V hUV p (p + 1) rfl
  have ho₁ := TopCat.mayerVietoris_exact₂ L U.isOpen V.isOpen hsets (q + 1)
  have ho₂ := TopCat.mayerVietoris_exact₃ L U.isOpen V.isOpen hsets (q + 1) q rfl
  have ho₃ := TopCat.mayerVietoris_exact₁ L U.isOpen V.isOpen hsets (q + 1) q rfl
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine bijective_of_exact_rows_with_unit
    (coToBiprod L U V p).hom (coFromBiprod L U V p).hom (coConnecting L U V hUV p (p + 1) rfl).hom
    (coToBiprod L U V (p + 1)).hom (homToBiprod L U V (q + 1)).hom (homFromBiprod L U V (q + 1)).hom
    (homConnecting L U V hUV (q + 1) q rfl).hom (homToBiprod L U V q).hom
    (openCompactSupportDuality o hn L p (q + 1) h (U ⊓ V)).hom
    (dualityBiprod o hn L U V p (q + 1) h).hom (o.dualityMap hn L p (q + 1) h).hom
    (openCompactSupportDuality o hn L (p + 1) q h' (U ⊓ V)).hom
    (dualityBiprod o hn L U V (p + 1) q h').hom u ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact congrArg ModuleCat.Hom.hom (duality_toBiprod o hn L U V p (q + 1) h).symm
  · exact congrArg ModuleCat.Hom.hom (duality_fromBiprod o hn L U V p (q + 1) h).symm
  · ext a
    exact (int_smul_eq_zsmul ((H L q).obj (Y (U ⊓ V))).isModule
      (u : ℤ) (homConnecting L U V hUV (q + 1) q rfl (o.dualityMap hn L p (q + 1) h a))).trans
      (hδ a)
  · exact congrArg ModuleCat.Hom.hom (duality_toBiprod o hn L U V (p + 1) q h').symm
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp co₁
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp co₂
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp co₃
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ho₁
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ho₂
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ho₃
  · exact ((ConcreteCategory.isIso_iff_bijective _).mp (hLocal _ hW _ _ h)).2
  · exact (ConcreteCategory.isIso_iff_bijective _).mp
      (dualityBiprod_isIso o hn L U V p (q + 1) h (hLocal _ hU _ _ h) (hLocal _ hV _ _ h))
  · exact (ConcreteCategory.isIso_iff_bijective _).mp (hLocal _ hW _ _ h')
  · exact ((ConcreteCategory.isIso_iff_bijective _).mp
      (dualityBiprod_isIso o hn L U V (p + 1) q h' (hLocal _ hU _ _ h') (hLocal _ hV _ _ h'))).1

include hUV in
/-- In complementary homological degree zero, local cap isomorphisms
and vanishing of the next compact-support group give the binary gluing
step at the right ends of the two sequences. -/
theorem isIso_dualityMap_of_openCover_zero
    (p : ℕ) (h : p + 0 = n)
    (hLocal : ∀ W ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))),
      IsIso (openCompactSupportDuality o hn L p 0 h W))
    (hVan : IsZero ((Y (U ⊓ V)).compactSupportCohomology IntegralUnit ℤ L (p + 1))) :
    IsIso (o.dualityMap hn L p 0 h) := by
  have hsets : (U : Set M) ∪ V = Set.univ :=
    congrArg (fun W : Opens (X (M := M)) => (W : Set M)) hUV
  have hU : U ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))) := by simp
  have hV : V ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))) := by simp
  have hW : U ⊓ V ∈ ({U,V,U ⊓ V} : Set (Opens (X (M := M)))) := by simp
  have co₁ := TopCat.compactSupportCohomologyMayerVietoris_exact₂ IntegralUnit ℤ L U V hUV p
  have co₂ := compactSupportMayerVietoris_exact_at_union IntegralUnit ℤ L U V hUV p (p + 1) rfl
  have ho₁ := TopCat.mayerVietoris_exact₂ L U.isOpen V.isOpen hsets 0
  have hE : Epi (homFromBiprod L U V 0) := TopCat.epi_mayerVietorisFromBiprod_zero L hsets
  have hC : Function.Surjective (coFromBiprod L U V p) := by
    intro x
    have hx : coConnecting L U V hUV p (p + 1) rfl x = 0 :=
      letI := ModuleCat.isZero_iff_subsingleton.1 hVan
      Subsingleton.elim _ _
    exact (ShortComplex.moduleCat_exact_iff _).mp co₂ x hx
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (coToBiprod L U V p).hom (coFromBiprod L U V p).hom
    (homToBiprod L U V 0).hom (homFromBiprod L U V 0).hom
    (openCompactSupportDuality o hn L p 0 h (U ⊓ V)).hom
    (dualityBiprod o hn L U V p 0 h).hom (o.dualityMap hn L p 0 h).hom
    ?_ ?_ ?_ ?_ ?_ ?_ hC ((ModuleCat.epi_iff_surjective _).mp hE)
  · exact congrArg ModuleCat.Hom.hom (duality_toBiprod o hn L U V p 0 h).symm
  · exact congrArg ModuleCat.Hom.hom (duality_fromBiprod o hn L U V p 0 h).symm
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp co₁
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ho₁
  · exact ((ConcreteCategory.isIso_iff_bijective _).mp (hLocal _ hW)).2
  · exact (ConcreteCategory.isIso_iff_bijective _).mp
      (dualityBiprod_isIso o hn L U V p 0 h (hLocal _ hU) (hLocal _ hV))

end PLaplaceGenus.CompactSupportDualityMV

#print axioms PLaplaceGenus.CompactSupportDualityMV.isIso_dualityMap_of_openCover_positive_of_signedConnecting

#print axioms PLaplaceGenus.CompactSupportDualityMV.isIso_dualityMap_of_openCover_zero
