import RadialNaturalGradientCriticalWinding
import PChartDualMatrixSmoothness
import ConjugateChartWirtinger
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Filter Set Function unitInterval Matrix Complex
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane

private theorem complexLoopWinding_eq_of_log_ratio
    {f g : C(I, ℂ)} (hf : f 0 = f 1) (hg : g 0 = g 1)
    (hf₀ : ∀ t, f t ≠ 0) (hg₀ : ∀ t, g t ≠ 0)
    (η : C(I, ℂ)) (hη : η 0 = η 1) (he : ∀ t, f t = Complex.exp (η t) * g t) :
    complexLoopWinding f hf hf₀ = complexLoopWinding g hg hg₀ := by
  let r : C(I, ℂ) := ⟨fun t => Complex.exp (η t), Complex.continuous_exp.comp η.continuous⟩
  have hr : r 0 = r 1 := congrArg Complex.exp hη
  have hr₀ (t : I) : r t ≠ 0 := Complex.exp_ne_zero _
  have hW : complexLoopWinding r hr hr₀ = 0 := winding_exp_of_closed_logarithm η hη
  have hProd := complexLoopWinding_mul r g hr hg hr₀ hg₀
  rw [hW, zero_add] at hProd
  exact (complexLoopWinding_eq_of_eq hf _ hf₀ _ he).trans hProd

/-- If the pointwise ratio of two loops has positive real part, its
principal logarithm is closed and the loops have equal winding. -/
theorem complexLoopWinding_eq_of_pos_real_ratio
    {f g : C(I, ℂ)} (hf : f 0 = f 1) (hg : g 0 = g 1)
    (hf₀ : ∀ t, f t ≠ 0) (hg₀ : ∀ t, g t ≠ 0)
    (hRe : ∀ t, 0 < (f t / g t).re) :
    complexLoopWinding f hf hf₀ = complexLoopWinding g hg hg₀ := by
  let η : C(I, ℂ) := ⟨fun t => Complex.log (f t / g t),
    (f.continuous.div g.continuous hg₀).clog fun t => Complex.mem_slitPlane_iff.2 (Or.inl (hRe t))⟩
  have hη : η 0 = η 1 := by
    change Complex.log (f 0 / g 0) = Complex.log (f 1 / g 1)
    rw [hf, hg]
  refine complexLoopWinding_eq_of_log_ratio hf hg hf₀ hg₀ η hη fun t => ?_
  change f t = Complex.exp (Complex.log (f t / g t)) * g t
  rw [Complex.exp_log (div_ne_zero (hf₀ t) (hg₀ t)), div_mul_cancel₀ _ (hg₀ t)]

theorem complexLoopWinding_eq_of_const_scale
    {f g : C(I, ℂ)} (hf : f 0 = f 1) (hg : g 0 = g 1)
    (hf₀ : ∀ t, f t ≠ 0) (hg₀ : ∀ t, g t ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (he : ∀ t, f t = a * g t) :
    complexLoopWinding f hf hf₀ = complexLoopWinding g hg hg₀ := by
  exact complexLoopWinding_eq_of_log_ratio hf hg hf₀ hg₀ (ContinuousMap.const I (Complex.log a)) rfl
    (fun t => by simpa only [ContinuousMap.const_apply, Complex.exp_log ha] using he t)

theorem chartComplexIso_apply (v : E) :
    chartComplexIso v = Complex.mk (WithLp.ofLp v 0) (WithLp.ofLp v 1) := by
  have h := congrArg conj (conjugateChartIso_apply v)
  change conj (conj (chartComplexIso v)) = _ at h
  rw [Complex.conj_conj] at h
  exact h.trans (Complex.ext (by simp) (by simp))

theorem chartComplexIso_quarterTurn (v : E) :
    chartComplexIso (weakChartQuarterTurn v) = Complex.I * chartComplexIso v := by
  rw [chartComplexIso_apply, chartComplexIso_apply, weakChartQuarterTurn_eq_mulVec, pChartQuarterTurnMatrix_mulVec]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem re_div_pos_of_real_inner_pos {z w : ℂ} (h : 0 < ⟪z, w⟫_ℝ) :
    0 < (w / z).re := by
  have hz : z ≠ 0 := fun hz => by simp [hz] at h
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hz)
  have hc : ⟪z, w⟫_ℝ = (w * conj z).re := by
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
    exact congrArg Complex.re (mul_comm _ _)
  simpa only [hc, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] using h

/-- A positive-definite weighted chart flux has positive real
ratio with its nonzero gradient in the ordinary complex coordinate. -/
theorem re_pChartFlux_div_pos {A : Mat₂} (hA : A.PosDef) (p : ℝ) {v : E} (hv : v ≠ 0) :
    0 < (chartComplexIso (WithLp.toLp 2 (pChartFlux p A (WithLp.ofLp v))) / chartComplexIso v).re := by
  apply re_div_pos_of_real_inner_pos
  rw [chartComplexIso.inner_map_map]
  have hv' : WithLp.ofLp v ≠ 0 := fun hz => hv (WithLp.ofLp_injective 2 hz)
  have hQ := hA.dotProduct_mulVec_pos hv'
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change pChartFlux p A (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v > 0
  rw [pChartFlux, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ WithLp.ofLp v)]
  exact mul_pos (Real.rpow_pos_of_pos hQ _) hQ

end PLaplaceGenus

#print axioms PLaplaceGenus.complexLoopWinding_eq_of_pos_real_ratio
#print axioms PLaplaceGenus.re_pChartFlux_div_pos
