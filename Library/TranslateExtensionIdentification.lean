import LocalH2Translation
import ZeroExtensionTranslation

open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal Topology
namespace PLaplaceGenus
variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)] {s : Set E}
local instance : (mu.restrict (univ : Set E)).IsAddHaarMeasure := by
  rw [Measure.restrict_univ]
  infer_instance

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Inside a domain mapped into itself, translation of its zero extension agrees with
translation of the original representative. -/
theorem translate_zeroExtension_ae (hs : MeasurableSet s) {h : E}
    (hh : MapsTo (· + h) s s) (f : Lp F p (mu.restrict s)) :
    ((mu.restrict (univ : Set E)).translateLp p h
      (extendByZeroLpₗᵢ ℝ mu hs.nullMeasurableSet (subset_univ s) f) : E → F)
      =ᵐ[mu.restrict s] fun x => f (x + h) := by
  have htr := Measure.coeFn_translateLp (mu := mu.restrict (univ : Set E)) h
    (extendByZeroLpₗᵢ ℝ mu hs.nullMeasurableSet (subset_univ s) f)
  have he := (measurePreserving_add_right (mu.restrict (univ : Set E)) h).quasiMeasurePreserving.ae_eq_comp
    (coeFn_extendByZeroLpₗᵢ ℝ hs.nullMeasurableSet (subset_univ s) f)
  filter_upwards [htr.filter_mono (ae_mono (Measure.restrict_mono_set mu (subset_univ s))),
    he.filter_mono (ae_mono (Measure.restrict_mono_set mu (subset_univ s))), ae_restrict_mem hs] with x hx hy hxs
  simp only [Function.comp_apply] at hx hy
  rw [hx, hy, indicator_of_mem (hh hxs)]

/-- Every component of a locally translated H² graph agrees with translation of its
zero extension, when the shift maps the domain into itself. -/
theorem translateH2_components_zeroExtension {Omega : Opens E} {h : E}
    (hh : MapsTo (· + h) Omega Omega) (u : Wkp mu Omega p 2) :
    (Wkp.value 2 (translateH2 hh u) =ᵐ[mu.restrict Omega]
      ((mu.restrict (univ : Set E)).translateLp p h
        (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ (Omega : Set E)) (Wkp.value 2 u)) : E → ℝ)) ∧
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (translateH2 hh u)) =ᵐ[mu.restrict Omega]
      ((mu.restrict (univ : Set E)).translateLp p h
        (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ (Omega : Set E))
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))) : E → IteratedGradient E 0)) ∧
    (Wkp.iteratedGradient 1 (translateH2 hh u) =ᵐ[mu.restrict Omega]
      ((mu.restrict (univ : Set E)).translateLp p h
        (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ (Omega : Set E))
          (Wkp.iteratedGradient 1 u)) : E → IteratedGradient E 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (translateH2_value_ae hh u).trans
      (translate_zeroExtension_ae Omega.isOpen.measurableSet hh (Wkp.value 2 u)).symm
  · exact (translateH2_gradient_ae hh u).trans
      (translate_zeroExtension_ae Omega.isOpen.measurableSet hh
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).symm
  · exact (translateH2_hessian_ae hh u).trans
      (translate_zeroExtension_ae Omega.isOpen.measurableSet hh (Wkp.iteratedGradient 1 u)).symm

#print axioms translateH2_components_zeroExtension
#print axioms translate_zeroExtension_ae
end PLaplaceGenus
