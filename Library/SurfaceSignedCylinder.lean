import SurfaceSignedExtensionTopology

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS 1 M]
variable {f : M → ℝ} {a ε : ℝ}
variable (e : PartialDiffeomorph BP HS (Boundary M × EuclideanHalfSpace 1) M ∞)
variable (he : e.source = (univ : Set (Boundary M)) ×ˢ normalIio ε)
variable (hzero : ∀ x : Boundary M, e (x, 0) = (x : M))
variable (hread : ∀ q ∈ e.source, f (e q) = q.2.val 0)
variable (ha : 0 < a) (haε : a ≤ ε)

def Cylinder (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (a : ℝ) :
    Opens (Boundary M × ℝ) := ⟨univ ×ˢ Ioo (-a) a, isOpen_univ.prod isOpen_Ioo⟩

omit [IsManifold (𝓡∂ 2) 1 M] in
include he ha haε in
private theorem source_normalRay (q : Cylinder M a) :
    (q.val.1, normalRay q.val.2) ∈ e.source := by
  rw [he]
  refine ⟨mem_univ _, ?_⟩
  rw [mem_normalIio, normalRay_coe_apply, max_lt_iff]
  exact ⟨q.property.2.2.trans_le haε, ha.trans_le haε⟩

def cylinderMap (q : Cylinder M a) : Ambient f a := by
  refine ⟨(e (q.val.1, normalRay q.val.2), q.val.2), ?_⟩
  by_cases ht : 0 ≤ q.val.2
  · refine Or.inl ?_
    rw [hread _ (source_normalRay e he ha haε q), normalRay_coe_apply, max_eq_left ht]
  · refine Or.inr ⟨?_, q.property.2.1, lt_of_not_ge ht⟩
    have hz : normalRay q.val.2 = 0 :=
      eq_zero_iff.mpr (by rw [normalRay_coe_apply, max_eq_right (le_of_not_ge ht)])
    rw [hz, hzero]
    exact q.val.1.property

omit [IsManifold (𝓡∂ 2) 1 M] in
theorem time_cylinderMap (q : Cylinder M a) :
    time (cylinderMap e he hzero hread ha haε q) = q.val.2 := rfl

omit [IsManifold (𝓡∂ 2) 1 M] in
theorem continuous_cylinderMap :
    Continuous (cylinderMap e he hzero hread ha haε) := by
  refine Continuous.subtype_mk ?_ _
  have hmap : Continuous (fun q : Cylinder M a ↦ (q.val.1, normalRay q.val.2)) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_normalRay.comp (continuous_snd.comp continuous_subtype_val))
  exact (e.contMDiffOn.continuousOn.comp_continuous hmap
    (source_normalRay e he ha haε)).prodMk (continuous_snd.comp continuous_subtype_val)

omit [IsManifold (𝓡∂ 2) 1 M] in
theorem isEmbedding_cylinderMap :
    IsEmbedding (cylinderMap e he hzero hread ha haε) := by
  let L : Ambient f a → Boundary M × ℝ := fun q ↦ ((e.symm q.val.1).1, q.val.2)
  have hleft : L ∘ cylinderMap e he hzero hread ha haε = Subtype.val := by
    funext q
    change ((e.symm (e (q.val.1, normalRay q.val.2))).1, q.val.2) = q.val
    have h := congrArg (fun r : Boundary M × EuclideanHalfSpace 1 ↦ r.1)
      (e.left_inv (source_normalRay e he ha haε q))
    exact Prod.ext h rfl
  have htarget : ∀ q : Cylinder M a,
      (cylinderMap e he hzero hread ha haε q).val.1 ∈ e.target :=
    fun q ↦ e.map_source (source_normalRay e he ha haε q)
  have hcontL : ContinuousOn L {q | q.val.1 ∈ e.target} :=
    (continuous_fst.comp_continuousOn (e.symm.contMDiffOn.continuousOn.comp
      (continuous_fst.comp continuous_subtype_val).continuousOn (fun _ hq ↦ hq))).prodMk
      (continuous_snd.comp continuous_subtype_val).continuousOn
  let g : Cylinder M a → {q : Ambient f a // q.val.1 ∈ e.target} :=
    fun q ↦ ⟨cylinderMap e he hzero hread ha haε q, htarget q⟩
  have hg : Continuous g := (continuous_cylinderMap e he hzero hread ha haε).subtype_mk _
  have hlg : (L ∘ Subtype.val) ∘ g = (Subtype.val : Cylinder M a → Boundary M × ℝ) := hleft
  have heg : IsEmbedding g := IsEmbedding.of_comp hg hcontL.domRestrict
    (hlg.symm ▸ IsEmbedding.subtypeVal)
  exact IsEmbedding.subtypeVal.comp heg

omit [IsManifold (𝓡∂ 2) 1 M] in
theorem range_cylinderMap
    (hsub : {x | f x < a} ⊆ e.target)
    (hfn : ∀ x, 0 ≤ f x) :
    range (cylinderMap e he hzero hread ha haε) = {q | time q < a} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property.2.2
  · intro hq
    rcases q.property with h | ⟨hx, hlo, hneg⟩
    · have hnon : 0 ≤ time q := by change 0 ≤ q.val.2; rw [h]; exact hfn _
      have htarget := hsub (show f q.val.1 < a from h ▸ hq)
      have hs := e.map_target htarget
      have ht := hread _ hs
      rw [e.right_inv htarget] at ht
      refine ⟨⟨((e.symm q.val.1).1, time q), mem_univ _,
        (neg_neg_of_pos ha).trans_le hnon, hq⟩, Subtype.ext ?_⟩
      apply Prod.ext
      · change e ((e.symm q.val.1).1, normalRay (time q)) = q.val.1
        have hnormal : normalRay (time q) = (e.symm q.val.1).2 := by
          rw [show time q = (e.symm q.val.1).2.val 0 from h.trans ht]
          exact normalRay_normalCoord _
        rw [hnormal, Prod.eta]
        exact e.toPartialEquiv.right_inv htarget
      · rfl
    · refine ⟨⟨(⟨q.val.1, hx⟩, time q), mem_univ _, hlo, hq⟩, Subtype.ext ?_⟩
      apply Prod.ext
      · change e (⟨q.val.1, hx⟩, normalRay (time q)) = q.val.1
        have hz : normalRay (time q) = 0 :=
          eq_zero_iff.mpr (by rw [normalRay_coe_apply]; exact max_eq_right hneg.le)
        rw [hz, hzero]
      · rfl

omit [IsManifold (𝓡∂ 2) 1 M] in
theorem isOpenEmbedding_cylinderMap
    (hsub : {x | f x < a} ⊆ e.target) (hfn : ∀ x, 0 ≤ f x) :
    IsOpenEmbedding (cylinderMap e he hzero hread ha haε) :=
  ⟨isEmbedding_cylinderMap e he hzero hread ha haε,
    by rw [range_cylinderMap e he hzero hread ha haε hsub hfn]
       exact isOpen_lt continuous_time continuous_const⟩

end PLaplaceGenus.SurfaceExtension
