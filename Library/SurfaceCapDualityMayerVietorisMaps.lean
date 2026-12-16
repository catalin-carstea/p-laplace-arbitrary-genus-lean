import SurfaceCapDualityDirectedUnion
import CompactSupportMayerVietorisIntersectionExact
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

noncomputable section

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti Opens

namespace PLaplaceGenus.CompactSupportDualityMV

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ)

abbrev IntegralUnit := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev X := TopCat.of M
abbrev Y (U : Opens (X (M := M))) := (Opens.toTopCat (X (M := M))).obj U
abbrev H (q : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L

local instance (U : Opens (X (M := M))) : ChartedSpace E (Y U) :=
  Opens.instChartedSpace (H := E) U

variable (U V : Opens (X (M := M)))

abbrev toU := (Opens.toTopCat (X (M := M))).map (homOfLE (inf_le_left : U ⊓ V ≤ U))
abbrev toV := (Opens.toTopCat (X (M := M))).map (homOfLE (inf_le_right : U ⊓ V ≤ V))

abbrev homToBiprod (q : ℕ) :=
  SSet.mayerVietorisToBiprod L (TopCat.toSSet.map (toU U V)) (TopCat.toSSet.map (toV U V)) q

abbrev homFromBiprod (q : ℕ) :=
  SSet.mayerVietorisFromBiprod L (TopCat.toSSet.map (Opens.inclusion' U))
    (TopCat.toSSet.map (Opens.inclusion' V)) q

abbrev homConnecting (hUV : U ⊔ V = ⊤) (p q : ℕ) (h : q + 1 = p) :=
  TopCat.mayerVietorisδ (X := X (M := M)) L U.isOpen V.isOpen
    (congrArg (fun W : Opens (X (M := M)) => (W : Set M)) hUV) p q h

abbrev coToBiprod (p : ℕ) :=
  TopCat.compactSupportCohomologyMayerVietorisToBiprod IntegralUnit ℤ L U V p

abbrev coFromBiprod (p : ℕ) :=
  TopCat.compactSupportCohomologyMayerVietorisFromBiprod IntegralUnit ℤ L U V p

abbrev coConnecting (hUV : U ⊔ V = ⊤) (p q : ℕ) (h : p + 1 = q) :=
  compactSupportMayerVietorisConnecting IntegralUnit ℤ L U V hUV p q h

abbrev dualityBiprod (p q : ℕ) (h : p + q = n) :=
  biprod.map (openCompactSupportDuality o hn L p q h U)
    (openCompactSupportDuality o hn L p q h V)

theorem duality_inclusion_naturality {A B : Opens (X (M := M))} (f : A ⟶ B)
    (p q : ℕ) (h : p + q = n) :
    TopCat.compactSupportCohomologyExtend (isOpenEmbedding_toTopCat_map f) p ≫
      openCompactSupportDuality o hn L p q h B =
    openCompactSupportDuality o hn L p q h A ≫
      (H L q).map ((Opens.toTopCat (X (M := M))).map f) := by
  have hg := Opens.isOpenEmbedding_toTopCat_map f
  have hc : (o.comap B.isOpenEmbedding).comap hg = o.comap A.isOpenEmbedding := by
    rw [o.comap_comap]
    apply o.comap_congr _ _
    exact congrArg (fun z : Y A ⟶ X => (z : A → M)) (Opens.toTopCat_map_comp_inclusion' f)
  have he := (o.comap B.isOpenEmbedding).compactSupportCohomologyExtend_dualityMap hn L hg p q h
  rw [hc] at he
  exact he

/-- The duality square at the first Mayer–Vietoris arrow, including the
minus sign on the second summand. -/
theorem duality_toBiprod (p q : ℕ) (h : p + q = n) :
    coToBiprod L U V p ≫ dualityBiprod o hn L U V p q h =
      openCompactSupportDuality o hn L p q h (U ⊓ V) ≫ homToBiprod L U V q := by
  apply biprod.hom_ext
  · unfold coToBiprod dualityBiprod homToBiprod
    erw [Category.assoc,Category.assoc,biprod.map_fst,
      TopCat.compactSupportCohomologyMayerVietorisToBiprod_fst_assoc,
      SSet.mayerVietorisToBiprod_fst]
    exact duality_inclusion_naturality o hn L (homOfLE inf_le_left) p q h
  · unfold coToBiprod dualityBiprod homToBiprod
    erw [Category.assoc,Category.assoc,biprod.map_snd,
      TopCat.compactSupportCohomologyMayerVietorisToBiprod_snd_assoc,
      SSet.mayerVietorisToBiprod_snd,Preadditive.neg_comp,Preadditive.comp_neg]
    exact congrArg Neg.neg (duality_inclusion_naturality o hn L (homOfLE inf_le_right) p q h)

/-- The duality square at the Mayer–Vietoris map into the union. -/
theorem duality_fromBiprod (p q : ℕ) (h : p + q = n) :
    coFromBiprod L U V p ≫ o.dualityMap hn L p q h =
      dualityBiprod o hn L U V p q h ≫ homFromBiprod L U V q := by
  apply biprod.hom_ext'
  · unfold coFromBiprod dualityBiprod homFromBiprod
    erw [TopCat.inl_compactSupportCohomologyMayerVietorisFromBiprod_assoc,
      biprod.inl_map_assoc,SSet.inl_mayerVietorisFromBiprod]
    exact o.compactSupportCohomologyExtend_dualityMap hn L U.isOpenEmbedding p q h
  · unfold coFromBiprod dualityBiprod homFromBiprod
    erw [TopCat.inr_compactSupportCohomologyMayerVietorisFromBiprod_assoc,
      biprod.inr_map_assoc,SSet.inr_mayerVietorisFromBiprod]
    exact o.compactSupportCohomologyExtend_dualityMap hn L V.isOpenEmbedding p q h

end PLaplaceGenus.CompactSupportDualityMV

#print axioms PLaplaceGenus.CompactSupportDualityMV.duality_toBiprod
#print axioms PLaplaceGenus.CompactSupportDualityMV.duality_fromBiprod
