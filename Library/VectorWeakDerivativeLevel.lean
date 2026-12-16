import TauCeti.Analysis.Sobolev.W1p.LevelSet
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

set_option backward.isDefEq.respectTransparency false in
/-- A vector weak derivative vanishes almost everywhere on a level
set, by the scalar Sobolev level-set theorem in a finite basis. -/
theorem ae_weakFDeriv_zero_on_vector_level
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ F)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {v : E → F} {D : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω v D) (hv : MemLp v p (μ.restrict (Ω : Set E)))
    (hD : MemLp D p (μ.restrict (Ω : Set E))) (a : F) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), v x = a → D x = 0 := by
  have hcomponent (i : ι) : ∀ᵐ x ∂μ.restrict (Ω : Set E), v x = a →
      (innerSL ℝ (e i)).comp (D x) = 0 := by
    let c := innerSL ℝ (e i)
    let T := ContinuousLinearMap.compL ℝ E F ℝ c
    obtain ⟨w, hw, hd⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (c.comp_memLp' hv) (T.comp_memLp' hD) (h.clm_comp c)
    filter_upwards [W1p.gradient_ae_eq_zero_on_level_set hp w (c a), hw, hd] with x hx hxv hxd ha
    have hz := hx (by rw [hxv]; exact congrArg c ha)
    change (W1p.gradient w : E → E) x = (InnerProductSpace.toDual ℝ E).symm (c.comp (D x)) at hxd
    rw [hz, ← map_zero (InnerProductSpace.toDual ℝ E).symm] at hxd
    exact ((InnerProductSpace.toDual ℝ E).symm.injective hxd).symm
  filter_upwards [ae_all_iff.2 hcomponent] with x hx hxa
  ext w : 1
  change D x w = 0
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_zero_right]
  exact congrArg (fun T : E →L[ℝ] ℝ => T w) (hx i hxa)

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_weakFDeriv_zero_on_vector_level
