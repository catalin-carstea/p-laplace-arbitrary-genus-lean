import SobolevChartFamily

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus.SobolevChartFamily

variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
variable [∀ i, IsFiniteMeasure (volume.restrict (a.domain i : Set ChartPlane))]

noncomputable def sectionsExponent (hpq : p ≤ q) : a.Sections (p := q) →L[ℝ] a.Sections (p := p) :=
  ContinuousLinearMap.pi fun i => (W1p.ofExponentLEL hpq).comp (ContinuousLinearMap.proj i)

omit [Fintype ι] in
theorem sectionsExponent_value (hpq : p ≤ q) (u : a.Sections (p := q)) (i : ι) :
    W1p.value (a.sectionsExponent hpq u i) =ᵐ[volume.restrict (a.domain i : Set ChartPlane)] W1p.value (u i) := by
  exact Filter.EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq (u i))

omit [Fintype ι] in
theorem sectionsExponent_gradient (hpq : p ≤ q) (u : a.Sections (p := q)) (i : ι) :
    W1p.gradient (a.sectionsExponent hpq u i) =ᵐ[volume.restrict (a.domain i : Set ChartPlane)] W1p.gradient (u i) := by
  exact Filter.EventuallyEq.of_eq (W1p.coeFn_gradient_ofExponentLE hpq (u i))

noncomputable def compatibleExponent (hpTop : p ≠ ∞) (hqTop : q ≠ ∞) (hpq : p ≤ q) :
    a.compatibleSubmodule (p := q) hqTop →L[ℝ] a.compatibleSubmodule (p := p) hpTop := by
  let T := (a.sectionsExponent hpq).comp (a.compatibleSubmodule hqTop).subtypeL
  refine T.codRestrict (a.compatibleSubmodule hpTop) ?_
  intro u
  apply a.mem_compatibleSubmodule_of_value_overlap hpTop
  intro i j
  have hi := ae_mono (Measure.restrict_mono (a.source_le i j) le_rfl) (a.sectionsExponent_value hpq u.1 i)
  have hj := ae_mono (Measure.restrict_mono (a.target_le i j) le_rfl) (a.sectionsExponent_value hpq u.1 j)
  have hj' := (a.transition i j).ae_comp hj
  filter_upwards [hi, hj', a.value_overlap_of_compatible hqTop u.1 u.2 i j] with x hi hj h
  exact hi.trans (h.trans hj.symm)

omit [Fintype ι] in
theorem compatibleExponent_apply (hpTop : p ≠ ∞) (hqTop : q ≠ ∞) (hpq : p ≤ q)
    (u : a.compatibleSubmodule (p := q) hqTop) (i : ι) :
    (a.compatibleExponent hpTop hqTop hpq u).1 i = W1p.ofExponentLEL hpq (u.1 i) := by
  simp [compatibleExponent, sectionsExponent]

omit [Fintype ι] in
theorem compatibleExponent_value (hpTop : p ≠ ∞) (hqTop : q ≠ ∞) (hpq : p ≤ q)
    (u : a.compatibleSubmodule (p := q) hqTop) (i : ι) :
    W1p.value ((a.compatibleExponent hpTop hqTop hpq u).1 i) =ᵐ[volume.restrict (a.domain i : Set ChartPlane)] W1p.value (u.1 i) := by
  rw [a.compatibleExponent_apply hpTop hqTop hpq u i, W1p.ofExponentLEL_apply]
  exact Filter.EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq _)

omit [Fintype ι] in
theorem compatibleExponent_gradient (hpTop : p ≠ ∞) (hqTop : q ≠ ∞) (hpq : p ≤ q)
    (u : a.compatibleSubmodule (p := q) hqTop) (i : ι) :
    W1p.gradient ((a.compatibleExponent hpTop hqTop hpq u).1 i) =ᵐ[volume.restrict (a.domain i : Set ChartPlane)] W1p.gradient (u.1 i) := by
  rw [a.compatibleExponent_apply hpTop hqTop hpq u i, W1p.ofExponentLEL_apply]
  exact Filter.EventuallyEq.of_eq (W1p.coeFn_gradient_ofExponentLE hpq _)

#print axioms compatibleExponent
#print axioms compatibleExponent_value
#print axioms compatibleExponent_gradient
#print axioms sectionsExponent_value
#print axioms sectionsExponent_gradient
end PLaplaceGenus.SobolevChartFamily
