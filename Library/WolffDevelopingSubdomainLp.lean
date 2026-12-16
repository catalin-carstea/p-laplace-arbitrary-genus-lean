import WolffDevelopingAtlasSubdomain
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

theorem measurePreserving_developingSubdomain_val (μ : Measure M) (D : Opens M) :
    MeasurePreserving (Subtype.val : D → M) (developingSubdomainMeasure μ D) (μ.restrict D) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe D.isOpen.measurableSet μ⟩

private theorem developingSubdomainLp_surjective (μ : Measure M) (D : Opens M) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (Subtype.val : D → M)
      (measurePreserving_developingSubdomain_val μ D)) := by
  intro u
  let f := Function.extend (Subtype.val : D → M) (u : D → ℝ) (0 : M → ℝ)
  let h := measurePreserving_developingSubdomain_val μ D
  have he : f ∘ (Subtype.val : D → M) = (u : D → ℝ) :=
    funext (Subtype.val_injective.extend_apply (u : D → ℝ) (0 : M → ℝ))
  have hf : Measurable f :=
    (MeasurableEmbedding.subtype_coe D.isOpen.measurableSet).measurable_extend
      (Lp.stronglyMeasurable u).measurable measurable_const
  have hf' : MemLp f 2 (μ.restrict D) := by
    rw [← h.map_eq]
    apply (memLp_map_measure_iff hf.aestronglyMeasurable h.aemeasurable).2
    rw [he]
    exact Lp.memLp u
  refine ⟨hf'.toLp f, ?_⟩
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving (hf'.toLp f) h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp hf'.coeFn_toLp).trans he.eventuallyEq)

/-- Restrict an actual ambient physical L² value to the open subdomain
carrier without changing its norm or losing any classes. -/
def developingSubdomainLpEquiv (μ : Measure M) (D : Opens M) :
    Lp ℝ 2 (μ.restrict D) ≃ₗᵢ[ℝ] Lp ℝ 2 (developingSubdomainMeasure μ D) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : D → M) (measurePreserving_developingSubdomain_val μ D))
    (developingSubdomainLp_surjective μ D)

theorem developingSubdomainLpEquiv_ae (μ : Measure M) (D : Opens M) (f : Lp ℝ 2 (μ.restrict D)) :
    (developingSubdomainLpEquiv μ D f : D → ℝ) =ᵐ[developingSubdomainMeasure μ D]
      (f : M → ℝ) ∘ Subtype.val :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_developingSubdomain_val μ D)

/-- The surface carrier change preserves the exact physical inverse-test
pairing in the developing graph. -/
theorem developingSubdomainLpEquiv_inner (μ : Measure M) (D : Opens M)
    (u v : Lp ℝ 2 (μ.restrict D)) :
    ⟪developingSubdomainLpEquiv μ D u, developingSubdomainLpEquiv μ D v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (developingSubdomainLpEquiv μ D).inner_map_map u v

#print axioms developingSubdomainLpEquiv
#print axioms developingSubdomainLpEquiv_inner
end PLaplaceGenus.Wolff
