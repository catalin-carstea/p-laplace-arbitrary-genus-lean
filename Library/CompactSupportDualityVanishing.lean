import SurfaceCapDualityDirectedUnion
import CompactSupportMayerVietorisUnionExact
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology AlgebraicTopology Module TauCeti

namespace PLaplaceGenus

private abbrev IntegralUnit := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Compactly supported cohomology of a Euclidean model vanishes outside
its dimension, by passage to local cohomology at one point. -/
theorem isZero_compactSupportCohomology_euclidean_of_ne
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n p : ℕ} (hn : finrank ℝ E = n) (hp : p ≠ n) (L : ModuleCat.{0} ℤ) :
    IsZero ((TopCat.of E).compactSupportCohomology IntegralUnit ℤ L p) := by
  let x : E := 0
  have : Subsingleton (Linear ℤ (ModuleCat.{0} ℤ)) := ⟨by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩
    congr
    exact Subsingleton.elim _ _⟩
  have h : IsZero ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of E))).singularCohomology
        IntegralUnit ℤ L p) := by
    convert isZero_singularCohomology_complSingleton_of_ne IntegralUnit L
      (OpenPartialHomeomorph.refl E) (show x ∈ (OpenPartialHomeomorph.refl E).source by trivial) hn hp
  exact h.of_iso (TopCat.compactSupportCohomologyEuclideanIso IntegralUnit ℤ L x p)

/-- Vanishing of compactly supported cohomology is preserved by a
directed union of opens. -/
theorem isZero_compactSupportCohomology_of_directedOpenCover
    {X : TopCat.{0}} [T2Space X] {J : Type} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    {U : J → Opens X} (hU : Monotone U) (hCover : ⨆ j, U j = ⊤)
    (L : ModuleCat.{0} ℤ) (p : ℕ)
    (hLocal : ∀ j, IsZero (((Opens.toTopCat X).obj (U j)).compactSupportCohomology IntegralUnit ℤ L p)) :
    IsZero (X.compactSupportCohomology IntegralUnit ℤ L p) := by
  apply ModuleCat.isZero_iff_subsingleton.2
  have hz (x : X.compactSupportCohomology IntegralUnit ℤ L p) : x = 0 := by
    obtain ⟨j,z,rfl⟩ := TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top hU hCover x
    have := ModuleCat.isZero_iff_subsingleton.1 (hLocal j)
    rw [Subsingleton.elim z 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Vanishing in degree p on the two pieces and in degree p+1 on their
intersection implies vanishing in degree p on the union. -/
theorem isZero_compactSupportCohomology_of_binaryOpenCover
    {X : TopCat.{0}} [T2Space X] (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (L : ModuleCat.{0} ℤ) (p : ℕ)
    (hU : IsZero (((Opens.toTopCat X).obj U).compactSupportCohomology IntegralUnit ℤ L p))
    (hV : IsZero (((Opens.toTopCat X).obj V).compactSupportCohomology IntegralUnit ℤ L p))
    (hI : IsZero (((Opens.toTopCat X).obj (U ⊓ V)).compactSupportCohomology IntegralUnit ℤ L (p + 1))) :
    IsZero (X.compactSupportCohomology IntegralUnit ℤ L p) := by
  let E := X.compactSupportCohomology IntegralUnit ℤ L p
  let HU := ((Opens.toTopCat X).obj U).compactSupportCohomology IntegralUnit ℤ L p
  let HV := ((Opens.toTopCat X).obj V).compactSupportCohomology IntegralUnit ℤ L p
  have : Subsingleton HU := ModuleCat.isZero_iff_subsingleton.1 hU
  have : Subsingleton HV := ModuleCat.isZero_iff_subsingleton.1 hV
  have hz (x : E) : x = 0 := by
    have hex := compactSupportMayerVietoris_exact_at_union IntegralUnit ℤ L U V hUV p (p + 1) rfl
    have hzero : compactSupportMayerVietorisConnecting IntegralUnit ℤ L U V hUV p (p + 1) rfl x = 0 :=
      letI := ModuleCat.isZero_iff_subsingleton.1 hI
      Subsingleton.elim _ _
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex x hzero
    have hy0 : (y : ↑(HU ⊞ HV)) = 0 := by
      rw [← ModuleCat.biprod_inl_fst_add_inr_snd_apply y]
      rw [Subsingleton.elim ((biprod.fst : HU ⊞ HV ⟶ HU) y) 0,
        Subsingleton.elim ((biprod.snd : HU ⊞ HV ⟶ HV) y) 0,map_zero,map_zero,zero_add]
    rw [← hy,hy0]
    exact map_zero _
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y => (hz x).trans (hz y).symm⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.isZero_compactSupportCohomology_euclidean_of_ne
#print axioms PLaplaceGenus.isZero_compactSupportCohomology_of_directedOpenCover
#print axioms PLaplaceGenus.isZero_compactSupportCohomology_of_binaryOpenCover
