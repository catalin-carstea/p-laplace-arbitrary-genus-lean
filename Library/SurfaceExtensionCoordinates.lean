import SurfaceSignedCylinder
import SurfaceOpenLift

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable {f : M → ℝ} {a ε : ℝ}
variable (e : PartialDiffeomorph BP HS (Boundary M × EuclideanHalfSpace 1) M ∞)
variable (he : e.source = (univ : Set (Boundary M)) ×ˢ normalIio ε)
variable (hzero : ∀ x : Boundary M, e (x, 0) = (x : M))
variable (hread : ∀ q ∈ e.source, f (e q) = q.2.val 0)
variable (ha : 0 < a) (haε : a ≤ ε)

theorem contMDiffAt_normalRay {t : ℝ} (ht : 0 < t) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ normalRay t := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hL (s : ℝ) : L s 0 = s := by simp [L, PiLp.smul_apply]
  have hmap : MapsTo L (Ioi (0 : ℝ)) (range (𝓡∂ 1)) := by
    intro u hu
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ L u 0
    rw [hL]
    exact le_of_lt hu
  have hc : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ ((𝓡∂ 1).symm ∘ L) (Ioi 0) :=
    (𝓡∂ 1).contMDiffOn_symm.comp L.contDiff.contMDiff.contMDiffOn hmap
  apply (hc.congr ?_).contMDiffAt (Ioi_mem_nhds ht)
  intro u hu
  apply Subtype.ext
  change (normalRay u).val = ((𝓡∂ 1).symm (L u)).val
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le (by rw [hL]; exact le_of_lt hu)]
  ext i
  rw [Subsingleton.elim i 0, normalRay_coe_apply, hL, max_eq_left (le_of_lt hu)]

include he haε in
omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- In the positive cylinder, projection to the original surface is a
smooth germ. -/
theorem contMDiffAt_cylinder_projection (q : Cylinder M a) (hq : 0 < q.val.2) :
    ContMDiffAt CP HS ∞ (fun z : Cylinder M a ↦ e (z.val.1, normalRay z.val.2)) q := by
  have hfst : ContMDiff CP (𝓡 1) ∞ (fun z : Cylinder M a ↦ z.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hsnd : ContMDiff CP 𝓘(ℝ) ∞ (fun z : Cylinder M a ↦ z.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hpair : ContMDiffAt CP BP ∞ (fun z : Cylinder M a ↦ (z.val.1, normalRay z.val.2)) q :=
    hfst.contMDiffAt.prodMk ((contMDiffAt_normalRay hq).comp q hsnd.contMDiffAt)
  have hsrc : (q.val.1, normalRay q.val.2) ∈ e.source := by
    rw [he]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_normalIio, normalRay_coe_apply, max_eq_left hq.le]
    exact q.property.2.2.trans_le haε
  exact (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hsrc)).comp q hpair

def toCylinderCoordinates (x : M) : Boundary M × ℝ := ((e.symm x).1, f x)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem contMDiffAt_toCylinderCoordinates (hf : ContMDiff HS 𝓘(ℝ) ∞ f)
    {x : M} (hx : x ∈ e.target) :
    ContMDiffAt HS CP ∞ (toCylinderCoordinates (f := f) e) x := by
  have hs := e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hx)
  exact ((contMDiff_fst (I := 𝓡 1) (J := 𝓡∂ 1)).contMDiffAt.comp x hs).prodMk hf.contMDiffAt

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem cylinderMap_coordinates_eq_embed (hsub : {x | f x < a} ⊆ e.target)
    (x : M) {q : Cylinder M a}
    (hq : q.val = toCylinderCoordinates (f := f) e x) :
    cylinderMap e he hzero hread ha haε q = embed f a x := by
  have hqt : q.val.2 = f x := congrArg Prod.snd hq
  have ht : f x < a := hqt ▸ q.property.2.2
  have htarget : x ∈ e.target := hsub ht
  have hft : f x = (e.symm x).2.val 0 :=
    (congrArg f (e.right_inv htarget)).symm.trans (hread (e.symm x) (e.map_target htarget))
  apply Subtype.ext
  change (e (q.val.1, normalRay q.val.2), q.val.2) = (x, f x)
  rw [hq]
  change (e ((e.symm x).1, normalRay (f x)), f x) = (x, f x)
  rw [show normalRay (f x) = (e.symm x).2 by rw [hft]; exact normalRay_normalCoord _]
  exact Prod.ext (e.right_inv htarget) rfl

end PLaplaceGenus.SurfaceExtension
