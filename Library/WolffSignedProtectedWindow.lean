import WolffEnlargedSublevelManifold
import SurfaceExtensionTangent

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "I" => 𝓡 2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

omit [T2Space M] [CompactSpace M] in
/-- A protected compact slow window in the boundaryless interior of
the carrier, with room around the entire larger forcing domain. -/
theorem Data.exists_enlargedSublevel_protectedSlowWindow
    (d : Data M) {δ : ℝ} (hδ : 0 < δ)
    (hS : IsCompact {z | d.signedDefiningFunction z ≤ δ}) :
    ∃ (W : Opens d.Space) (K : Set W),
      (W : Set d.Space) = {z | d.signedDefiningFunction z < δ} ∧ IsCompact K ∧
      (∀ z ∈ interior K, d.signedDefiningFunction (z : d.Space) ≤ 3*δ/4) ∧
      ∀ (z : W), d.signedDefiningFunction (z : d.Space) ≤ 2*δ/3 → z ∈ interior K := by
  let f := d.signedDefiningFunction
  have hf : Continuous f := d.smooth_signedDefiningFunction.continuous
  let W : Opens d.Space := ⟨{z | f z < δ},isOpen_lt hf continuous_const⟩
  let B : Set d.Space := {z | f z ≤ 3*δ/4}
  let K : Set W := Subtype.val ⁻¹' B
  have hBs : B ⊆ {z | f z ≤ δ} := by
    intro z hz
    exact (show f z ≤ 3*δ/4 from hz).trans (by linarith)
  have hBW : B ⊆ W := by
    intro z hz
    exact (show f z ≤ 3*δ/4 from hz).trans_lt (by linarith)
  have hB : IsCompact B := hS.of_isClosed_subset (isClosed_le hf continuous_const) hBs
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff,show K = Subtype.val ⁻¹' B from rfl, image_preimage_eq_inter_range,
      Subtype.range_coe,inter_eq_left.mpr hBW]
    exact hB
  have hO : IsOpen {z : W | f (z : d.Space) < 3*δ/4} :=
    isOpen_lt (hf.comp continuous_subtype_val) continuous_const
  refine ⟨W,K,rfl,hK,fun z hz => interior_subset hz,?_⟩
  intro z hz
  have hOK : {z : W | f (z : d.Space) < 3*δ/4} ⊆ K := fun x hx =>
    (show f (x : d.Space) < 3*δ/4 from hx).le
  change f (z : d.Space) ≤ 2*δ/3 at hz
  have hgap : 2*δ/3 < 3*δ/4 := by linarith only [hδ]
  exact interior_maximal hOK hO (hz.trans_lt hgap)

omit [T2Space M] [CompactSpace M] in
/-- The original surface maps smoothly and immersively into the closed
carrier, with image in its open regular solving region. -/
theorem Data.exists_original_in_enlargedSublevel
    (d : Data M) {δ : ℝ} (hδ : 0 < δ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    ∃ j : M → S, ContMDiff HS HS ∞ j ∧ IsEmbedding j ∧
      (∀ x, Injective (mfderiv HS HS j x)) ∧
      (∀ x, (j x).val = d.inclusion x) ∧
      ∀ x, d.signedDefiningFunction (j x).val < δ / 3 := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  change ∃ j : M → S, ContMDiff HS HS ∞ j ∧ IsEmbedding j ∧ _
  obtain ⟨hMan,hval,_,_⟩ := d.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hMan
  have hFront (x : M) : d.signedDefiningFunction (d.inclusion x) ≤ 0 := by
    have hx : d.inclusion x ∈ range d.inclusion := mem_range_self _
    rw [d.inclusion_sublevel] at hx
    exact hx
  let W : Opens d.Space := ⟨{z | d.signedDefiningFunction z < δ},
    isOpen_lt d.smooth_signedDefiningFunction.continuous continuous_const⟩
  let r (x : M) : W := ⟨d.inclusion x,(hFront x).trans_lt hδ⟩
  have hr : ContMDiff HS I ∞ r :=
    (ContMDiff.subtypeVal_comp_iff W r).mp d.smooth_inclusion
  obtain ⟨j,hj,_,hjval⟩ := d.enlargedSublevel_openLift hδ W Subset.rfl
  let l := j ∘ r
  have hRead (x : M) : (l x).val = d.inclusion x := hjval (r x)
  have hEq : (Subtype.val : S → d.Space) ∘ l = d.inclusion := funext hRead
  have hl := hj.comp hr
  have hEmb : IsEmbedding l := IsEmbedding.subtypeVal.of_comp_iff.mp (hEq.symm ▸ d.inclusion_embedding)
  refine ⟨l,hl,hEmb,?_,hRead,fun x => ?_⟩
  · intro x
    have hinj := d.inclusion_mfderiv_injective x
    rw [← hEq,mfderiv_comp x (hval.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))] at hinj
    exact fun _ _ he => hinj (congrArg (mfderiv HS I (Subtype.val : S → d.Space) (l x)) he)
  · rw [hRead]
    exact (hFront x).trans_lt (div_pos hδ (by norm_num))

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_enlargedSublevel_protectedSlowWindow
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_original_in_enlargedSublevel
