import SurfaceDoubleTopology

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable (d : Data M)

private theorem normalSource (q : Cylinder M d.a) :
    (q.val.1, normalRay |q.val.2|) ∈ d.e.source := by
  rw [d.source]
  refine ⟨mem_univ _, ?_⟩
  rw [mem_normalIio, normalRay_coe_apply, max_eq_left (abs_nonneg _)]
  exact (abs_lt.mpr q.property.2).trans_le d.width_le

/-- The actual signed collar in the double. On either side of the seam
the original collar is evaluated at the magnitude of the signed time. -/
def cylinder (q : Cylinder M d.a) : Space d := by
  refine ⟨(d.e (q.val.1, normalRay |q.val.2|), q.val.2), ?_⟩
  rw [d.read _ (normalSource d q), normalRay_coe_apply, max_eq_left (abs_nonneg _)]

theorem signedTime_cylinder (q : Cylinder M d.a) :
    signedTime d (cylinder d q) = q.val.2 := rfl

theorem continuous_cylinder : Continuous (cylinder d) := by
  refine Continuous.subtype_mk ?_ _
  have hmap : Continuous (fun q : Cylinder M d.a ↦ (q.val.1, normalRay |q.val.2|)) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_normalRay.comp (continuous_abs.comp (continuous_snd.comp continuous_subtype_val)))
  exact (d.e.contMDiffOn.continuousOn.comp_continuous hmap
    (normalSource d)).prodMk (continuous_snd.comp continuous_subtype_val)

theorem isEmbedding_cylinder : IsEmbedding (cylinder d) := by
  let L : Space d → Boundary M × ℝ := fun q ↦ ((d.e.symm q.val.1).1, q.val.2)
  have hleft : L ∘ cylinder d = Subtype.val := by
    funext q
    change ((d.e.symm (d.e (q.val.1, normalRay |q.val.2|))).1, q.val.2) = q.val
    have h := congrArg (fun r : Boundary M × EuclideanHalfSpace 1 ↦ r.1)
      (d.e.left_inv (normalSource d q))
    exact Prod.ext h rfl
  have htarget : ∀ q : Cylinder M d.a, (cylinder d q).val.1 ∈ d.e.target :=
    fun q ↦ d.e.map_source (normalSource d q)
  have hcont : ContinuousOn L {q | q.val.1 ∈ d.e.target} :=
    (continuous_fst.comp_continuousOn (d.e.symm.contMDiffOn.continuousOn.comp
      (continuous_fst.comp continuous_subtype_val).continuousOn (fun _ hq ↦ hq))).prodMk
      (continuous_snd.comp continuous_subtype_val).continuousOn
  let g : Cylinder M d.a → {q : Space d // q.val.1 ∈ d.e.target} :=
    fun q ↦ ⟨cylinder d q, htarget q⟩
  have hg : Continuous g := (continuous_cylinder d).subtype_mk _
  have hlg : (L ∘ Subtype.val) ∘ g = (Subtype.val : Cylinder M d.a → Boundary M × ℝ) := hleft
  have heg : IsEmbedding g := IsEmbedding.of_comp hg hcont.domRestrict
    (hlg.symm ▸ IsEmbedding.subtypeVal)
  exact IsEmbedding.subtypeVal.comp heg

theorem cylinder_range : range (cylinder d) = {q | |signedTime d q| < d.a} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact abs_lt.mpr p.property.2
  · intro hq
    have htarget := d.sublevel (show d.f q.val.1 < d.a from q.property ▸ hq)
    have hs := d.e.map_target htarget
    have ht := d.read _ hs
    rw [d.e.right_inv htarget] at ht
    refine ⟨⟨((d.e.symm q.val.1).1, signedTime d q), mem_univ _,
      (abs_lt.mp hq).1, (abs_lt.mp hq).2⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    change d.e ((d.e.symm q.val.1).1, normalRay |signedTime d q|) = q.val.1
    rw [show |signedTime d q| = (d.e.symm q.val.1).2.val 0 from q.property.trans ht,
      normalRay_normalCoord, Prod.eta]
    exact d.e.right_inv htarget

theorem cylinder_openEmbedding : IsOpenEmbedding (cylinder d) :=
  ⟨isEmbedding_cylinder d, by
    rw [cylinder_range]
    exact isOpen_lt (continuous_abs.comp (continuous_signedTime d)) continuous_const⟩

end PLaplaceGenus.SurfaceDouble
