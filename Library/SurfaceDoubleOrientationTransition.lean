import SurfaceCollarArea
import AreaFormRayPullback

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

local instance : IsManifold (𝓡 1) ∞ (Boundary M) :=
  TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)

def sheetTime (back : Bool) (t : ℝ) : ℝ := if back then -t else t

def sheetNormal (back : Bool) (q : Boundary M × ℝ) : Boundary M × EuclideanHalfSpace 1 :=
  (q.1, normalRay (sheetTime back q.2))

def sheetBlock (back : Bool) : (E₁ × ℝ) →L[ℝ] (E₁ × E₁) :=
  (ContinuousLinearMap.id ℝ E₁).prodMap (if back then -normalLinear else normalLinear)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem smooth_sheetNormal {back : Bool} {q : Boundary M × ℝ} (hq : 0 < sheetTime back q.2) :
    ContMDiffAt CP BP ∞ (sheetNormal back) q := by
  have htime : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (sheetTime back) := by
    cases back
    · exact contMDiff_id
    · exact contMDiff_id.neg
  exact contMDiffAt_fst.prodMk ((contMDiffAt_normalRay hq).comp q
    (htime.comp contMDiff_snd).contMDiffAt)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem mfderiv_sheetNormal {back : Bool} {q : Boundary M × ℝ} (hq : 0 < sheetTime back q.2) :
    mfderiv CP BP (sheetNormal back) q = sheetBlock back := by
  have htime : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (sheetTime back) := by
    cases back
    · exact contMDiff_id
    · exact contMDiff_id.neg
  have hn := (contMDiffAt_normalRay hq).mdifferentiableAt (by simp)
  change mfderiv CP BP (Prod.map id (normalRay ∘ sheetTime back)) q = _
  have hi : ContMDiff (𝓡 1) (𝓡 1) ∞ (id : Boundary M → Boundary M) := contMDiff_id
  rw [mfderiv_prodMap (hi.mdifferentiableAt (by simp))
      (hn.comp q.2 (htime.mdifferentiableAt (by simp))),
    mfderiv_id, mfderiv_comp q.2 hn (htime.mdifferentiableAt (by simp)), mfderiv_normalRay hq]
  cases back
  · have h : mfderiv 𝓘(ℝ) 𝓘(ℝ) (sheetTime false) q.2 = ContinuousLinearMap.id ℝ ℝ :=
      mfderiv_id
    rw [h]
    rfl
  · have h : mfderiv 𝓘(ℝ) 𝓘(ℝ) (sheetTime true) q.2 = -ContinuousLinearMap.id ℝ ℝ := by
      change mfderiv 𝓘(ℝ) 𝓘(ℝ) (-id) q.2 = _
      rw [mfderiv_neg, mfderiv_id]
      rfl
    rw [h]
    apply ContinuousLinearMap.ext
    intro v
    exact Prod.ext rfl (map_neg normalLinear v.2)

variable (d : Data M)

def sheetProjection (back : Bool) (q : Boundary M × ℝ) : M :=
  d.e (sheetNormal back q)

theorem smooth_sheetProjection {back : Bool} {q : Boundary M × ℝ}
    (h₀ : 0 < sheetTime back q.2) (ha : sheetTime back q.2 < d.a) :
    ContMDiffAt CP HS ∞ (sheetProjection d back) q := by
  have hs := halfCollar_source d q.1 h₀.le ha
  exact (d.e.contMDiffOn.contMDiffAt (d.e.open_source.mem_nhds hs)).comp q (smooth_sheetNormal h₀)

private theorem reflected_pullOther {B : E₁ × E₁ →L[ℝ] E₁ × E₁ →L[ℝ] ℝ}
    (hB : ∀ u v, B u v = -B v u) :
    -pullBilinear (sheetBlock true) B = pullBilinear (sheetBlock false) B := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change -B (u.1, -normalLinear u.2) (v.1, -normalLinear v.2) =
    B (u.1, normalLinear u.2) (v.1, normalLinear v.2)
  rw [skewForm_neg_second B hB (u.1, normalLinear u.2) (v.1, normalLinear v.2), neg_neg]

set_option maxHeartbeats 1200000 in
/-- The signed collar induces the original orientation on the front and
the reversed orientation on the back. The comparison uses the actual
smooth projection to the relevant interior in the double. -/
theorem signedCollarArea_sheetTransition (A : AreaFormOn HS M univ) {back : Bool}
    {q : Boundary M × ℝ} (h₀ : 0 < sheetTime back q.2) (ha : sheetTime back q.2 < d.a) :
    let P := pullBilinear (mfderiv CP HS (sheetProjection d back) q)
      (A.form (sheetProjection d back q))
    SameOrientation
      (show BilinearModel (E₁ × ℝ) from if back then -P else P)
      (show BilinearModel (E₁ × ℝ) from (signedCollarArea d A).form q) := by
  dsimp only
  have hs := halfCollar_source d q.1 h₀.le ha
  have he := (d.e.contMDiffOn.contMDiffAt (d.e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hn := (smooth_sheetNormal h₀).mdifferentiableAt (by simp)
  have hread :
      pullBilinear (mfderiv CP HS (sheetProjection d back) q) (A.form (sheetProjection d back q)) =
        pullBilinear (sheetBlock back)
          (show BilinearModel (E₁ × E₁) from (halfCollarArea d A).form (sheetNormal back q)) := by
    change pullBilinear (mfderiv CP HS (d.e ∘ sheetNormal back) q)
      (A.form ((d.e ∘ sheetNormal back) q)) = _
    rw [mfderiv_comp q he hn, mfderiv_sheetNormal h₀]
    ext v w
    rfl
  rw [hread]
  let B : BilinearModel (E₁ × E₁) := (halfCollarArea d A).form (sheetNormal back q)
  have hskew : ∀ u v, B u v = -B v u := (halfCollarArea d A).skew _ hs
  have hgiven := (halfCollarArea_sameOrientation d A q.1 h₀.le ha).pullback (sheetBlock false)
  cases back
  · exact hgiven
  · change SameOrientation (-pullBilinear (sheetBlock true) B) _
    rw [reflected_pullOther hskew]
    exact hgiven

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.signedCollarArea_sheetTransition
