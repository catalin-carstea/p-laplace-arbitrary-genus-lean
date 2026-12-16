import DirichletLowerExponent
import TauCeti.Analysis.Sobolev.W1p.Extension

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Opens E} [IsFiniteMeasure (μ.restrict (U : Set E))]
  [IsFiniteMeasure (μ.restrict (V : Set E))]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The lower-exponent Dirichlet jet is compatible with zero extension,
including when the source and target have different boundaries. -/
theorem W1p.ofExponentLEL_extendByZeroL (hU : U ≤ V) (hpq : p ≤ q) (u : W1p0 μ U q) :
    W1p.ofExponentLEL hpq (W1p0.extendByZeroL hU u : W1p μ V q) =
      (W1p0.extendByZeroL hU
        ⟨W1p.ofExponentLEL hpq (u : W1p μ U q),
          W1p.ofExponentLEL_mem_w1p0Submodule hpq u.property⟩ : W1p μ V p) := by
  let ν := μ.restrict (V : Set E)
  let u' : W1p0 μ U p := ⟨W1p.ofExponentLEL hpq (u : W1p μ U q),
    W1p.ofExponentLEL_mem_w1p0Submodule hpq u.property⟩
  have hvI : (fun x => W1p.value (u' : W1p μ U p) x) =ᵐ[μ.restrict (U : Set E)]
      W1p.value (u : W1p μ U q) :=
    (Filter.EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq (u : W1p μ U q)))
  have hEq : (U : Set E).indicator (W1p.value (u' : W1p μ U p)) =ᵐ[ν]
      (U : Set E).indicator (W1p.value (u : W1p μ U q)) := by
    have h := ae_restrict_of_ae (μ := μ) (s := (V : Set E)) ((ae_restrict_iff' U.isOpen.measurableSet).1 hvI)
    filter_upwards [h] with x hx
    by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, hx hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]
  apply W1p.ext_value
  apply Lp.ext
  refine ((Filter.EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq (W1p0.extendByZeroL hU u : W1p μ V q)))).trans ?_
  rw [W1p0.value_extendByZeroL, W1p0.value_extendByZeroL]
  exact (coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
    (W1p.value (u : W1p μ U q))).trans (hEq.symm.trans
      (coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU)
        (W1p.value (u' : W1p μ U p))).symm)

end PLaplaceGenus

#print axioms PLaplaceGenus.W1p.ofExponentLEL_extendByZeroL
