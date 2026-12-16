import RelativeCapMayerVietorisSupports
import FundamentalClassOnOpenSupport
import SurfaceCapDualityMayerVietorisMaps

noncomputable section

open Set CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

private abbrev FCmvZ := ModuleCat.of ℤ (ULift.{0} ℤ)

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  (L : ModuleCat.{0} ℤ)

private abbrev FCmvX := TopCat.of M

local instance (W : Opens (FCmvX (M := M))) :
    ChartedSpace E ((Opens.toTopCat (FCmvX (M := M))).obj W) :=
  Opens.instChartedSpace (H := E) W

def relativePreimageEmbedding (W : Opens (FCmvX (M := M))) (A : Set M)
    (K : Set W) (hK : Subtype.val ⁻¹' A = K) :
    TopPair.ofSubset (X := (Opens.toTopCat (FCmvX (M := M))).obj W) Kᶜ ⟶
      TopPair.ofSubset (Aᶜ : Set (FCmvX (M := M))) :=
  TopPair.ofSubsetMap (Opens.inclusion' W) fun x hx hy =>
    hx (hK.subset (show x ∈ Subtype.val ⁻¹' A from hy))

/-- The signed Mayer–Vietoris square on one compact support pair,
using the actual fundamental classes on the union and intersection. -/
theorem capFundamentalClassOn_mayerVietorisδ
    (U V : Opens (FCmvX (M := M))) (hUV : U ⊔ V = ⊤)
    (S T : Set M) (hS : IsCompact S) (hT : IsCompact T) (hSU : S ⊆ U) (hTV : T ⊆ V)
    (p q : ℕ) (h : p + (q + 1) = n)
    (a : (TopPair.ofSubset ((S ∪ T)ᶜ : Set (FCmvX (M := M)))).singularCohomology FCmvZ ℤ L p)
    (K : Set (U ⊓ V : Opens (FCmvX (M := M))))
    (hP : Subtype.val ⁻¹' (S ∩ T) = K) (hK : IsCompact K) :
    CompactSupportDualityMV.homConnecting L U V hUV (q + 1) q rfl
        (o.capFundamentalClassOn hn L (hS.union hT) p (q + 1) h a) =
      ((-1 : ℤ) ^ (p + 1)) •
        ((o.comap (U ⊓ V).isOpenEmbedding).capFundamentalClassOn hn L hK (p + 1) q (by omega)
          (TopPair.singularCohomologyMap (relativePreimageEmbedding (U ⊓ V) (S ∩ T) K hP) (p + 1)
            (cohomologySupportConnecting FCmvZ ℤ L hS.isClosed hT.isClosed p (p + 1) rfl a))) := by
  subst K
  obtain rfl : n = p + q + 1 := by omega
  let W := U ⊓ V
  let z := o.fundamentalClassOn hn (hS.union hT)
  let zW := (o.comap W.isOpenEmbedding).fundamentalClassOn hn hK
  let e := relativePreimageEmbedding W (S ∩ T) _ rfl
  have hRange : S ∩ T ⊆ range (Opens.inclusion' W) := by
    intro x hx
    exact ⟨⟨x,hSU hx.1,hTV hx.2⟩,rfl⟩
  have hInter : IsCompact (S ∩ T) := hS.inter_right hT.isClosed
  have hzW := localHomologyMap_fundamentalClassOn_preimage o hn W.isOpenEmbedding
    hInter hK rfl hRange
  have hzW' : TopPair.singularHomologyMap e FCmvZ (p + q + 1) zW =
      o.fundamentalClassOn hn hInter := by
    erw [localHomologyMap_def] at hzW
    exact hzW
  have hIso : IsIso (TopPair.singularHomologyMap e FCmvZ (p + q + 1)) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset FCmvZ W.isOpen
      hInter.isClosed (fun _ hx => ⟨hSU hx.1,hTV hx.2⟩) (p + q + 1)
  obtain ⟨cW,hCW,hCap⟩ := exists_relativeCap_supportConnecting_boundary (FCmvX (M := M))
    L U V hUV S T hS hT hSU hTV p q (p + q) rfl a z
  have hRestr := o.localHomologyRestriction_fundamentalClassOn_of_subset hn
    (hS.union hT) hInter (inter_subset_left.trans subset_union_left : S ∩ T ⊆ S ∪ T)
  rw [localHomologyRestriction_def] at hRestr
  have hcW_eq : cW = zW := by
    apply (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap e FCmvZ (p+q+1))).1
    exact hCW.trans (hRestr.trans hzW'.symm)
  erw [hcW_eq] at hCap
  erw [HomologicalOrientation.capFundamentalClassOn_apply, HomologicalOrientation.capFundamentalClassOn_apply]
  exact hCap

end PLaplaceGenus

#print axioms PLaplaceGenus.capFundamentalClassOn_mayerVietorisδ
