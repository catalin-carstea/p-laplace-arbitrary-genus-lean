import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.TestFunction

noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ContDiff Convolution Distributions

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]

/-- Directional reading of the real derivative of a scalar function. -/
abbrev scalarPartial (v : E) (f : E → ℝ) : E → ℝ :=
  fun x => fderiv ℝ f x v

/-- Mollification with the kernel on the right, so the directional
derivatives act on the smooth and compactly supported factor. -/
abbrev scalarMollification (μ : Measure E) (κ f : E → ℝ) : E → ℝ :=
  f ⋆[lsmul ℝ ℝ, μ] κ

theorem scalarPartial_mollification [SFinite μ] {κ f : E → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hκc : HasCompactSupport κ) (hf : LocallyIntegrable f μ)
    (v x : E) : scalarPartial v (scalarMollification μ κ f) x =
      scalarMollification μ (scalarPartial v κ) f x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  change fderiv ℝ (f ⋆[L, μ] κ) x v = (f ⋆[L, μ] fun y => fderiv ℝ κ y v) x
  have hD := hκc.hasFDerivAt_convolution_right L hf hκ x
  rw [hD.fderiv]
  exact convolution_precompR_apply L hf (hκc.fderiv ℝ)
    (hκ.continuous_fderiv one_ne_zero) x v

omit [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem scalarMollification_apply (κ f : E → ℝ) (x : E) :
    scalarMollification μ κ f x = ∫ y, f y * κ (x - y) ∂μ := by
  simp only [scalarMollification, convolution_def, lsmul_apply, smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem scalarPartial_reflected_kernel {κ : E → ℝ} (hκ : Differentiable ℝ κ) (v x y : E) :
    scalarPartial v (fun z => κ (x - z)) y = -scalarPartial v κ (x - y) := by
  have hy := (hκ (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (κ ∘ (x - ·)) y v = -(fderiv ℝ κ (x - y) v)
  rw [hy.fderiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem scalarPartial_neg {f : E → ℝ} (hf : Differentiable ℝ f) (v x : E) :
    scalarPartial v (fun y => -f y) x = -scalarPartial v f x := by
  change fderiv ℝ (-f) x v = -(fderiv ℝ f x v)
  rw [(hf x).hasFDerivAt.neg.fderiv]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_scalarPartial {κ : E → ℝ} (hκ : ContDiff ℝ 2 κ) (v : E) :
    ContDiff ℝ 1 (scalarPartial v κ) :=
  (hκ.fderiv_right (by norm_num)).clm_apply contDiff_const

omit [MeasurableSpace E] [BorelSpace E] in
theorem scalarPartial_reflected_kernel_two {κ : E → ℝ} (hκ : ContDiff ℝ 2 κ)
    (v w x y : E) : scalarPartial v (scalarPartial w (fun z => κ (x - z))) y =
      scalarPartial v (scalarPartial w κ) (x - y) := by
  have hκw := (contDiff_scalarPartial hκ w).differentiable one_ne_zero
  have hd : Differentiable ℝ (fun z => scalarPartial w κ (x - z)) :=
    hκw.comp ((differentiable_const x).sub differentiable_id)
  rw [show scalarPartial w (fun z => κ (x - z)) = (fun z => -scalarPartial w κ (x - z)) from
      funext (scalarPartial_reflected_kernel (hκ.differentiable (by norm_num)) w x),
    scalarPartial_neg hd,
    scalarPartial_reflected_kernel hκw, neg_neg]

omit [MeasurableSpace E] [BorelSpace E] in
theorem scalarPartial_comm {κ : E → ℝ} (hκ : ContDiff ℝ 2 κ) (v w x : E) :
    scalarPartial v (scalarPartial w κ) x = scalarPartial w (scalarPartial v κ) x := by
  have hd := (hκ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  change fderiv ℝ (fun y => (fderiv ℝ κ y) w) x v = fderiv ℝ (fun y => (fderiv ℝ κ y) v) x w
  rw [fderiv_clm_apply hd (differentiableAt_const w), fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using (hκ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

/-- The translate of a reflected kernel is an admissible distribution
test once its support is contained in the chart domain. -/
def reflectedKernelTest {Ω : Opens E} {κ : E → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (x : E)
    (hx : tsupport (fun y => κ (x - y)) ⊆ Ω) : 𝓓(Ω, ℝ) :=
  ⟨fun y => κ (x - y), hκ.comp (contDiff_const.sub contDiff_id),
    hκc.comp_homeomorph (Homeomorph.subLeft x), hx⟩

#print axioms scalarPartial_mollification
#print axioms scalarPartial_reflected_kernel

end PLaplaceGenus.Wolff
