import WolffSignedProtectedWindow

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The larger forcing sublevel has its closure inside the open
region protected by the ambient recursion. -/
theorem Data.enlargedSublevel_protectedSlowImage
    (d : Data M) {δ : ℝ} (hδ : 0 < δ)
    (W : Opens d.Space) (hW : (W : Set d.Space) = {z | d.signedDefiningFunction z < δ})
    (K : Set W)
    (hK : ∀ z : W, d.signedDefiningFunction z.val ≤ 2*δ/3 → z ∈ interior K) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    ∀ (j : W → S), (∀ z, (j z).val = z.val) → (∀ z, j z ∈ (HS).interior S) →
      IsOpen (j '' interior K) ∧ (j '' interior K) ⊆ (HS).interior S ∧
      closure {x : S | d.signedDefiningFunction x.val < 2*δ/3} ⊆ j '' interior K := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  dsimp only
  intro j hj hjInt
  have hImg : j '' interior K =
      (Subtype.val : S → d.Space) ⁻¹' ((Subtype.val : W → d.Space) '' interior K) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(hj z).symm⟩
    · rintro ⟨z,hz,hzx⟩
      exact ⟨z,hz,Subtype.ext ((hj z).trans hzx)⟩
  refine ⟨?_,?_,?_⟩
  · rw [hImg]
    exact (W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior).preimage continuous_subtype_val
  · rintro _ ⟨z,_,rfl⟩
    exact hjInt z
  · have hf : Continuous (fun x : S => d.signedDefiningFunction x.val) :=
      d.smooth_signedDefiningFunction.continuous.comp continuous_subtype_val
    have hCl := closure_minimal
      (show {x : S | d.signedDefiningFunction x.val < 2*δ/3} ⊆
        {x : S | d.signedDefiningFunction x.val ≤ 2*δ/3} from fun x hx => (show d.signedDefiningFunction x.val < 2*δ/3 from hx).le)
      (isClosed_le hf continuous_const)
    intro x hx
    have hx' : d.signedDefiningFunction x.val ≤ 2*δ/3 := hCl hx
    have hxW : x.val ∈ (W : Set d.Space) := by
      rw [hW]
      exact hx'.trans_lt (by linarith)
    let z : W := ⟨x.val,hxW⟩
    exact ⟨z,hK z hx',Subtype.ext (hj z)⟩

/-- The protected slow image has compact closure inside the carrier
interior when the signed function stays below the larger buffer level. -/
theorem Data.enlargedSublevel_protectedSlowImage_closure
    (d : Data M) {δ : ℝ} (hδ : 0 < δ)
    (W : Opens d.Space) (K : Set W)
    (hK : ∀ z ∈ interior K, d.signedDefiningFunction z.val ≤ 3*δ/4)
    (hS : IsCompact {z | d.signedDefiningFunction z ≤ δ}) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    ∀ j : W → S, (∀ z, (j z).val = z.val) →
      IsCompact (closure (j '' interior K)) ∧ closure (j '' interior K) ⊆ (HS).interior S := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  dsimp only
  intro j hj
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hf : Continuous (fun x : S => d.signedDefiningFunction x.val) :=
    d.smooth_signedDefiningFunction.continuous.comp continuous_subtype_val
  have hImg : j '' interior K ⊆ {x : S | d.signedDefiningFunction x.val ≤ 3*δ/4} := by
    rintro _ ⟨z,hz,rfl⟩
    change d.signedDefiningFunction (j z).val ≤ 3*δ/4
    rw [hj z]
    exact hK z hz
  have hCl := closure_minimal hImg (isClosed_le hf continuous_const)
  obtain ⟨_,_,_,hInterior,_⟩ := d.enlargedSublevel_geometry hδ
  refine ⟨isClosed_closure.isCompact,?_⟩
  rw [hInterior]
  exact fun x hx => (show d.signedDefiningFunction x.val ≤ 3*δ/4 from hCl hx).trans_lt (by linarith)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_protectedSlowImage

#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_protectedSlowImage_closure
