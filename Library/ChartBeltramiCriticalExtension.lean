import WeightedChartGradientBeltrami

open Set Function Filter Complex
open scoped ContDiff Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

theorem continuousOn_chartComplexGradient_of_contDiffOn_one {Ω : Set E}
    (hΩ : IsOpen Ω) {U : E → ℝ} (hU : ContDiffOn ℝ 1 U Ω) :
    ContinuousOn (chartComplexGradient U) Ω := by
  have h i : ContinuousOn (fun x => chartDifferential U x i) Ω :=
    (hU.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hc := Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ((h 0).prodMk (h 1).neg)
  convert hc using 1
  funext x
  apply Complex.ext <;> simp [chartComplexGradient]

/-- A complex gradient reads one less derivative than its scalar
potential on every open chart patch. -/
theorem contDiffOn_chartComplexGradient_of_fderiv {Ω : Set E} (hΩ : IsOpen Ω)
    {U : E → ℝ} {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) (hU : ContDiffOn ℝ n U Ω) :
    ContDiffOn ℝ m (chartComplexGradient U) Ω := by
  have h i : ContDiffOn ℝ m (fun x => chartDifferential U x i) Ω :=
    (hU.fderiv_of_isOpen hΩ hmn).clm_apply contDiffOn_const
  have h := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn ((h 0).prodMk (h 1).neg)
  convert h using 1
  funext x
  apply Complex.ext <;> simp [chartComplexGradient]

/-- The conjugated complex gradient is C¹ wherever the planar
potential is C². -/
theorem contDiffOn_chartComplexGradient {Ω : Set E} (hΩ : IsOpen Ω)
    {U : E → ℝ} (hU : ContDiffOn ℝ 2 U Ω) : ContDiffOn ℝ 1 (chartComplexGradient U) Ω :=
  contDiffOn_chartComplexGradient_of_fderiv hΩ (by norm_num) hU

/-- For a C¹ complex field, both Wirtinger derivatives are continuous
ordinary functions on the open chart. -/
theorem continuousOn_chartWirtinger {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (chartWirtingerZ f) Ω ∧ ContinuousOn (chartWirtingerBarZ f) Ω := by
  have h (i : Fin 2) : ContinuousOn (fun x => fderiv ℝ f x (e i)) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hI : ContinuousOn (fun x => Complex.I * fderiv ℝ f x (e 1)) Ω :=
    continuousOn_const.mul (h 1)
  exact ⟨((h 0).sub hI).div_const 2, ((h 0).add hI).div_const 2⟩

/-- A continuous Wirtinger inequality extends from the nonzero locus
of a C¹ field to the entire open chart, including every zero. -/
theorem chartWirtinger_inequality_on_of_nonzero {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContDiffOn ℝ 1 f Ω) {k d : ℝ}
    (hI : ∀ x ∈ Ω, f x ≠ 0 →
      ‖chartWirtingerBarZ f x‖ ≤ k * ‖chartWirtingerZ f x‖ + d * ‖f x‖) :
    ∀ x ∈ Ω, ‖chartWirtingerBarZ f x‖ ≤ k * ‖chartWirtingerZ f x‖ + d * ‖f x‖ := by
  obtain ⟨hZ, hL⟩ := continuousOn_chartWirtinger hΩ hf
  let P := {x | x ∈ Ω ∧ f x ≠ 0}
  let b := fun x => k * ‖chartWirtingerZ f x‖ + d * ‖f x‖
  have hb : ContinuousOn b Ω :=
    (continuousOn_const.mul hZ.norm).add (continuousOn_const.mul hf.continuousOn.norm)
  intro x hx
  by_cases hc : x ∈ closure P
  · have hsub : P ⊆ Ω := fun _ hy => hy.1
    exact ContinuousWithinAt.closure_le hc ((hL.norm x hx).mono hsub) ((hb x hx).mono hsub)
      (fun y hy => hI y hy.1 hy.2)
  · have hzero : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [hΩ.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds hc] with y hy hny
      by_contra hn
      exact hny (subset_closure (show y ∈ P from ⟨hy, hn⟩))
    have hd : fderiv ℝ f x = 0 := hzero.fderiv_eq.trans (fderiv_const_apply _)
    have hfx : f x = 0 := hzero.eq_of_nhds
    simp [chartWirtingerZ, chartWirtingerBarZ, hd, hfx]

/-- The covector sup norm is controlled by the complex gradient norm. -/
theorem norm_chartDifferential_le_norm_chartComplexGradient (U : E → ℝ) (x : E) :
    ‖chartDifferential U x‖ ≤ ‖chartComplexGradient U x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  fin_cases i
  · exact Complex.abs_re_le_norm (chartComplexGradient U x)
  · change ‖chartDifferential U x 1‖ ≤ ‖chartComplexGradient U x‖
    simpa [chartComplexGradient, Real.norm_eq_abs] using Complex.abs_im_le_norm (chartComplexGradient U x)

theorem chartComplexGradient_eq_zero_iff (U : E → ℝ) (x : E) :
    chartComplexGradient U x = 0 ↔ chartDifferential U x = 0 := by
  constructor
  · intro h
    have hn := norm_chartDifferential_le_norm_chartComplexGradient U x
    rw [h, norm_zero, norm_le_zero_iff] at hn
    exact hn
  · intro h
    simp [chartComplexGradient, h, Complex.ext_iff]

end PLaplaceGenus

#print axioms PLaplaceGenus.chartWirtinger_inequality_on_of_nonzero
#print axioms PLaplaceGenus.chartComplexGradient_eq_zero_iff
