import VectorLineDifferenceCriterion
import TauCeti.Analysis.Sobolev.DifferenceQuotient

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An L² field whose difference quotients are uniformly bounded in
basis directions is weakly differentiable with L² differential. -/
theorem exists_weakFDerivOn_of_uniform_diffquot
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : MemLp f 2 μ)
    {C : ℝ≥0∞} (hCtop : C ≠ ⊤)
    (hDiff : ∀ (v : E), ‖v‖ = 1 → ∀ (t : ℝ), t ≠ 0 → |t| ≤ 1 →
      eLpNorm (fun x => t⁻¹ * (f (x + t • v) - f x)) 2 μ ≤ C) :
    ∃ D : E → E →L[ℝ] ℝ, HasWeakFDerivOn μ ⊤ f D ∧ MemLp D 2 μ := by
  classical
  have hloc : LocallyIntegrableOn f (⊤ : Opens E) μ := (hf.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).locallyIntegrableOn _
  have hL (i : ι) : ∃ g : Lp ℝ 2 (μ.restrict ((⊤ : Opens E) : Set E)),
      HasWeakLineDerivOn μ ⊤ f (g : E → ℝ) (e i) := by
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < 1 :=
      mem_nhdsWithin_of_mem_nhds
        (continuous_abs.continuousAt.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1)))
    have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), |t| < 1 ∧ t ≠ 0 :=
      (hsmall.and self_mem_nhdsWithin).frequently
    have hsub (S : Set E) (_ : S ⊆ ((⊤ : Opens E) : Set E)) (_ : IsCompact S) :
        ∃ᶠ t in 𝓝[≠] (0 : ℝ), eLpNorm (fun x => t⁻¹ * (f (x + t • e i) - f x)) 2
          (μ.restrict S) ≤ ENNReal.ofReal C.toReal := by
      refine hfreq.mono fun t ht => ?_
      rw [ENNReal.ofReal_toReal hCtop]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hDiff (e i) (e.norm_eq_one i) t ht.2 ht.1.le)
    obtain ⟨g, _, hg⟩ := exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      hloc (e i) ENNReal.toReal_nonneg hsub
    exact ⟨g, hg⟩
  choose g hg using hL
  let G := fun x => ∑ i, g i x • innerSL ℝ (e i)
  have hG : HasWeakFDerivOn μ ⊤ f G := by
    apply e.toBasis.hasWeakFDerivOn_of_forall hloc
    intro i
    have hRead : (fun x => G x (e i)) = (g i : E → ℝ) := by
      funext x
      simp [G, e.inner_eq_ite, eq_comm]
    simpa only [OrthonormalBasis.coe_toBasis, hRead] using hg i
  have hGLp : MemLp G 2 μ := by
    let U (i : ι) (x : E) : E →L[ℝ] ℝ := g i x • innerSL ℝ (e i)
    have hU (i : ι) : MemLp (U i) 2 μ := by
      have hi : MemLp (g i : E → ℝ) 2 μ := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (g i)
      exact (ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (e i))).comp_memLp' hi
    change MemLp (fun x => ∑ i, U i x) 2 μ
    exact memLp_finsetSum (μ := μ) (p := (2 : ℝ≥0∞)) (f := U) (Finset.univ : Finset ι) (fun i _ => hU i)
  exact ⟨G, hG, hGLp⟩


end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakFDerivOn_of_uniform_diffquot
