import ReflectionL2Product
import TauCeti.MeasureTheory.Function.Lp.Norm
open MeasureTheory Set
open scoped ENNReal
namespace PLaplaceGenus

/-- A scalar field on the positive half-plane, continued by two normal scales. -/
noncomputable def twoScaleScalar (f : ℝ × ℝ → ℝ) (a b : ℝ) : ℝ × ℝ → ℝ :=
  {z : ℝ × ℝ | 0 < z.1}.piecewise f
    (fun z => a * f (-z.1,z.2) + b * f (-(2*z.1),z.2))

/-- Each scalar coordinate of the two-scale reflection is L² on the full plane,
and satisfies the explicit squared norm estimate. -/
theorem twoScaleScalar_memLp_bound (f : ℝ × ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
    (hpos : Integrable (fun z => f z ^ 2) ((volume.restrict (Ioi 0)).prod volume)) :
    ∃ hm : MemLp (twoScaleScalar f a b) 2 (volume : Measure (ℝ × ℝ)),
      ‖hm.toLp (twoScaleScalar f a b)‖ ^ 2 ≤
        (1 + 2 * a ^ 2 + b ^ 2) * ∫ z, f z ^ 2 ∂((volume.restrict (Ioi 0)).prod volume) := by
  classical
  let S : Set (ℝ × ℝ) := {z | 0 < z.1}
  let g : ℝ × ℝ → ℝ := fun z => a * f (-z.1,z.2) + b * f (-(2*z.1),z.2)
  have hs : MeasurableSet S := isOpen_lt continuous_const continuous_fst |>.measurableSet
  have hspos : S = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by ext x; simp [S]
  have hsneg : Sᶜ = Iic (0 : ℝ) ×ˢ (univ : Set ℝ) := by ext x; simp [S, not_lt]
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hneg := reflection_two_scale_product_integrable (ν := volume) f hf a b hpos
  have hp' : IntegrableOn (fun z => f z ^ 2) S (volume : Measure (ℝ × ℝ)) := by
    change Integrable (fun z => f z ^ 2) ((volume : Measure (ℝ × ℝ)).restrict S)
    rw [hspos, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    exact hpos
  have hn' : IntegrableOn (fun z => g z ^ 2) Sᶜ (volume : Measure (ℝ × ℝ)) := by
    change Integrable (fun z => g z ^ 2) ((volume : Measure (ℝ × ℝ)).restrict Sᶜ)
    rw [hsneg, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    exact hneg
  have hsquare : (fun z => twoScaleScalar f a b z ^ 2) =
      S.piecewise (fun z => f z ^ 2) (fun z => g z ^ 2) := by
    funext z
    by_cases hz : z ∈ S <;> simp [twoScaleScalar, S, g, hz]
  have hint : Integrable (fun z => twoScaleScalar f a b z ^ 2) (volume : Measure (ℝ × ℝ)) := by
    rw [hsquare]
    exact Integrable.piecewise hs.nullMeasurableSet hp' hn'
  have hmeas : AEStronglyMeasurable (twoScaleScalar f a b) (volume : Measure (ℝ × ℝ)) := by
    exact AEStronglyMeasurable.piecewise hs.nullMeasurableSet
      hf.aestronglyMeasurable.restrict hg.aestronglyMeasurable.restrict
  let hm := (memLp_two_iff_integrable_sq hmeas).2 hint
  refine ⟨hm, ?_⟩
  rw [MemLp.norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsquare, integral_piecewise hs hp' hn', hsneg, hspos,
    Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.restrict_prod_eq_prod_univ]
  exact reflection_two_scale_total_product_bound (ν := volume) f hf a b hpos

#print axioms twoScaleScalar_memLp_bound
end PLaplaceGenus
