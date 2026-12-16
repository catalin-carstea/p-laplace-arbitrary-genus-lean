module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped NNReal ENNReal ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

private theorem fderiv_complex_exp_neg (z : ℂ) :
    fderiv ℝ (fun w : ℂ => Complex.exp (-w)) z =
      (-Complex.exp (-z)) • ContinuousLinearMap.id ℝ ℂ := by
  have h := ((Complex.hasDerivAt_exp (-z)).comp z ((hasDerivAt_id z).neg)).hasFDerivAt
  have hr := (h.restrictScalars ℝ).fderiv
  change fderiv ℝ (Complex.exp ∘ Neg.neg) z = _
  rw [hr]
  ext w
  simp [smul_eq_mul]
  ring

theorem memLp_continuousOn_compact {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) (p : ℝ≥0∞) :
    MemLp f p ((volume : Measure ℂ).restrict K) := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact (memLp_top_of_bound (hf.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono hC)).mono_exponent le_top

/-- A continuous weak solution of the scalar Beltrami inhomogeneous
equation gives an integrating factor. Multiplying by its negative
exponential removes the zeroth-order term in the actual weak
derivative, with the same measurable principal coefficient. -/
theorem weakBeltrami_exp_neg_mul
    {Ω : Opens ℂ} {f S μ α a b A B : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hS : ContinuousOn S Ω)
    (hfD : HasWeakFDerivOn (volume : Measure ℂ) Ω f (fun z => wirtingerPartsCLM (a z) (b z)))
    (hSD : HasWeakFDerivOn (volume : Measure ℂ) Ω S (fun z => wirtingerPartsCLM (A z) (B z)))
    (hfL : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      MemLp (fun z => wirtingerPartsCLM (a z) (b z)) 2 (volume.restrict K))
    (hSL : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      MemLp (fun z => wirtingerPartsCLM (A z) (B z)) 2 (volume.restrict K))
    (hfe : ∀ᵐ z ∂(volume : Measure ℂ).restrict (Ω : Set ℂ), b z = μ z * a z + α z * f z)
    (hSe : ∀ᵐ z ∂(volume : Measure ℂ).restrict (Ω : Set ℂ), B z = μ z * A z + α z) :
    let G := fun z => Complex.exp (-S z) * f z
    let A' := fun z => Complex.exp (-S z) * (a z - f z * A z)
    HasWeakFDerivOn (volume : Measure ℂ) Ω G
      (fun z => wirtingerPartsCLM (A' z) (μ z * A' z)) := by
  let E := fun z => Complex.exp (-S z)
  let DS := fun z => wirtingerPartsCLM (A z) (B z)
  let DE := fun z => (-E z) • DS z
  have hE : ContinuousOn E Ω := Complex.continuous_exp.comp_continuousOn hS.neg
  have hc : ContDiff ℝ 1 (fun w : ℂ => Complex.exp (-w)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp contDiff_id.neg
  have hED : HasWeakFDerivOn (volume : Measure ℂ) Ω E DE := by
    have h := hSD.contDiff_comp hS hc
    refine h.congr_ae_deriv (Eventually.of_forall fun z => ?_)
    change (fderiv ℝ (fun w : ℂ => Complex.exp (-w)) (S z)).comp (DS z) = DE z
    rw [fderiv_complex_exp_neg]
    ext w
    simp [DE, E]
  have hEL (K : Set ℂ) (hK : IsCompact K) (hKO : K ⊆ Ω) :
      MemLp DE 2 ((volume : Measure ℂ).restrict K) := by
    have hEm : MemLp E ∞ ((volume : Measure ℂ).restrict K) :=
      memLp_continuousOn_compact hK (hE.mono hKO) ∞
    exact hEm.neg.smul (hSL K hK hKO)
  have hprod := hED.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℂ)
    (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by simp) (by simp) (by simp) (by simp) ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
    hfD
    (fun K hK hKO => memLp_continuousOn_compact hK (hE.mono hKO) 2)
    hEL
    (fun K hK hKO => memLp_continuousOn_compact hK (hf.mono hKO) 2)
    hfL
  apply hprod.congr_ae_deriv
  filter_upwards [hfe, hSe] with z hzf hzS
  ext w
  simp only [add_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    DE, smul_apply, DS, wirtingerPartsCLM_apply, smul_eq_mul, E]
  rw [hzf, hzS]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.weakBeltrami_exp_neg_mul
