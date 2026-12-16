import TranslateExtensionIdentification
open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal Topology
namespace PLaplaceGenus
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ENNReal} [Fact (1 ≤ p)] {Omega : Opens E}

local instance : (mu.restrict (univ : Set E)).IsAddHaarMeasure := by
  rw [Measure.restrict_univ]
  infer_instance

 theorem restricted_zero_translate_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Type*} {l : Filter I} (hp : p ≠ ⊤) (h : I → E)
    (h0 : Tendsto h l (𝓝 0)) (f : Lp F p (mu.restrict Omega)) :
      Tendsto (fun i => Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using Measure.restrict_mono_set mu (subset_univ (Omega : Set E)))
        ((mu.restrict (univ : Set E)).translateLp p (h i)
          (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ (Omega : Set E)) f)))
        l (𝓝 f) :=
    (zeroExtension_translate_restrict_tendsto hp Omega.isOpen.measurableSet f).comp h0

/-- Local translations preserving an open domain converge in the full canonical H²
norm as their shift tends to zero. -/
theorem translateH2_tendsto {I : Type*} {l : Filter I} (hp : p ≠ ⊤)
    (h : I → E) (hh : ∀ i, MapsTo (· + h i) Omega Omega)
    (h0 : Tendsto h l (𝓝 0)) (u : Wkp mu Omega p 2) :
    Tendsto (fun i => translateH2 (hh i) u) l (𝓝 u) := by
  apply (Wkp.tendsto_iff_lowerOrder_iteratedGradient 1).2
  constructor
  · apply (Wkp.tendsto_iff_lowerOrder_iteratedGradient 0).2
    constructor
    · have hc := restricted_zero_translate_comp hp h h0 (Wkp.value 2 u)
      convert hc using 1
      funext i
      apply Lp.ext
      have hi := (translateH2_components_zeroExtension (hh i) u).1
      exact hi.trans (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm
      · rw [Wkp.value_succ, Wkp.value_succ, Wkp.value_zero]
    · have hc := restricted_zero_translate_comp hp h h0 (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
      convert hc using 1
      funext i
      apply Lp.ext
      have hi := (translateH2_components_zeroExtension (hh i) u).2.1
      exact hi.trans (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm
  · have hc := restricted_zero_translate_comp hp h h0 (Wkp.iteratedGradient 1 u)
    convert hc using 1
    funext i
    apply Lp.ext
    have hi := (translateH2_components_zeroExtension (hh i) u).2.2
    exact hi.trans (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm

#print axioms translateH2_tendsto
end PLaplaceGenus
