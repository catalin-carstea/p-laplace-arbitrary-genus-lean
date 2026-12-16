import WolffDevelopingSubdomainLp
import WolffLpRestriction

noncomputable section

open Set Function MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus.Wolff

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Physical restriction from one developing subdomain carrier to a
smaller one, through the common ambient area space. -/
def developingNestedSubdomainLpRestrictionL (μ : Measure M) {D U : Opens M} (hDU : D ≤ U) :
    Lp ℝ 2 (developingSubdomainMeasure μ U) →L[ℝ] Lp ℝ 2 (developingSubdomainMeasure μ D) :=
  (developingSubdomainLpEquiv μ D).toLinearIsometry.toContinuousLinearMap.comp
    ((lpMeasureRestrictionL (Measure.restrict_mono_set μ hDU)).comp
      (developingSubdomainLpEquiv μ U).symm.toLinearIsometry.toContinuousLinearMap)

theorem developingNestedSubdomainLpRestrictionL_norm_le (μ : Measure M) {D U : Opens M}
    (hDU : D ≤ U) (u : Lp ℝ 2 (developingSubdomainMeasure μ U)) :
    ‖developingNestedSubdomainLpRestrictionL μ hDU u‖ ≤ ‖u‖ := by
  change ‖developingSubdomainLpEquiv μ D
    (lpMeasureRestrictionL (Measure.restrict_mono_set μ hDU)
      ((developingSubdomainLpEquiv μ U).symm u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (lpMeasureRestrictionL_norm_apply_le _ _).trans
    ((developingSubdomainLpEquiv μ U).symm.norm_map u).le

theorem developingNestedSubdomainLpRestrictionL_ae (μ : Measure M) {D U : Opens M}
    (hDU : D ≤ U) (u : Lp ℝ 2 (developingSubdomainMeasure μ U)) :
    (developingNestedSubdomainLpRestrictionL μ hDU u : D → ℝ) =ᵐ[developingSubdomainMeasure μ D]
      fun x => u ⟨x.val, hDU x.property⟩ := by
  let g : Lp ℝ 2 (μ.restrict U) := (developingSubdomainLpEquiv μ U).symm u
  let r := lpMeasureRestrictionL (Measure.restrict_mono_set μ hDU) g
  let f : D → U := fun x => ⟨x.val, hDU x.property⟩
  have hD := measurePreserving_developingSubdomain_val μ D
  have hU := measurePreserving_developingSubdomain_val μ U
  have hMeas : Measurable f := measurable_subtype_coe.subtype_mk
  have hMap : Measure.map f (developingSubdomainMeasure μ D) ≤ developingSubdomainMeasure μ U := by
    have he : Measure.map (Subtype.val : U → M) (Measure.map f (developingSubdomainMeasure μ D)) =
        μ.restrict D := by
      rw [Measure.map_map measurable_subtype_coe hMeas, show Subtype.val ∘ f = (Subtype.val : D → M) from rfl]
      exact hD.map_eq
    let m := Measure.map f (developingSubdomainMeasure μ D)
    let n := developingSubdomainMeasure μ U
    let coe : U → M := Subtype.val
    have hEmbed : MeasurableEmbedding coe := MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
    have hle : Measure.map coe m ≤ Measure.map coe n := by
      change Measure.map (Subtype.val : U → M) (Measure.map f (developingSubdomainMeasure μ D)) ≤
        Measure.map (Subtype.val : U → M) (developingSubdomainMeasure μ U)
      rw [he, hU.map_eq]
      exact Measure.restrict_mono_set μ hDU
    intro s
    calc
      m s = Measure.map coe m (coe '' s) := by rw [hEmbed.map_apply, preimage_image_eq _ hEmbed.injective]
      _ ≤ Measure.map coe n (coe '' s) := hle _
      _ = n s := by rw [hEmbed.map_apply, preimage_image_eq _ hEmbed.injective]
  have hf : QuasiMeasurePreserving f (developingSubdomainMeasure μ D) (developingSubdomainMeasure μ U) :=
    ⟨hMeas.aemeasurable, Measure.absolutelyContinuous_of_le hMap⟩
  have hu := developingSubdomainLpEquiv_ae μ U g
  rw [show developingSubdomainLpEquiv μ U g = u from (developingSubdomainLpEquiv μ U).apply_symm_apply u] at hu
  have hR := hD.quasiMeasurePreserving.ae_eq_comp
    (lpMeasureRestrictionL_apply_ae (Measure.restrict_mono_set μ hDU) g)
  exact (developingSubdomainLpEquiv_ae μ D r).trans (hR.trans (hf.ae_eq_comp hu).symm)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.developingNestedSubdomainLpRestrictionL_ae
#print axioms PLaplaceGenus.Wolff.developingNestedSubdomainLpRestrictionL_norm_le
