import HolChartForms
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Lemma 7 (weighted gradient bound): planar pieces

Chart-local ingredients of Lemma 7 of `inverse-uniqueness.tex`, with the Wirtinger conventions
`dz`, `dzbar` of `HolChartForms`.

* `dzbar_conductivityField` : for real `s, v` with
  `2 s v_{z z̄} + s_z v_{z̄} + s_{z̄} v_z = 0` (the conductivity equation `div (s ∇v) = 0`
  in Wirtinger form), the coefficient `A = s v_z` satisfies
  `∂̄A = (s_{z̄} / (2 s)) A - (s_z / (2 s)) conj A`.
* `norm_dzbar_conductivityField_le` : `‖∂̄A‖ ≤ (‖s_z‖ / s) ‖A‖` (and `‖s_z‖ = ‖∇s‖ / 2`).
* `four_dzbar_dz_eq_laplacian` : `4 ∂̄∂F = ΔF`; `conductivity_wirtinger_of_div` : the divergence
  form `s Δv + ∇s · ∇v = 0` implies the Wirtinger form; `conductivityField_of_div` : both
  conclusions above from the divergence form.
* `dzbar_cexp_neg_mul` : `∂̄ (e^{-b} A) = e^{-b} (∂̄A - (∂̄b) A)`.
* `differentiableOn_cexp_neg_mul` : if `∂̄A = (∂̄b) A` on an open set, `e^{-b} A` is holomorphic.
* `norm_regularizedQuotient_le`, `norm_sub_regularizedQuotient_mul_le` : the regularized
  quotient `α_ε = ∂̄A · conj A / (|A|² + ε² G)` has `‖α_ε‖ ≤ c` and `‖∂̄A - α_ε A‖ ≤ c ε √G / 2`
  whenever `‖∂̄A‖ ≤ c ‖A‖` (here `G > 0` is the metric weight, `G = 1` in the flat case).
* `differentiableOn_of_tendstoUniformlyOn_dzbar` : a uniform limit on an open set of `C¹`
  functions whose `∂̄` tends uniformly to zero is holomorphic (Morera).
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Topology ComplexConjugate Interval Laplacian

noncomputable section

namespace PLaplaceGenus

/-! ### Part 1: the conductivity field `A = s v_z` -/

/-- For a real function, `∂̄f = conj (∂f)`. -/
theorem dzbar_ofReal_eq_conj_dz (f : ℂ → ℝ) (z : ℂ) :
    dzbar (fun w => (f w : ℂ)) z = conj (dz (fun w => (f w : ℂ)) z) :=
  conjWirtingerDeriv_ofReal_comp_apply f z 1

/-- **Wirtinger identity for the conductivity field.** If `s, v` are real and
`2 s v_{z z̄} + s_z v_{z̄} + s_{z̄} v_z = 0` at `z`, then `A = s v_z` satisfies
`∂̄A = (s_{z̄} / (2 s)) A - (s_z / (2 s)) conj A` at `z`. -/
theorem dzbar_conductivityField {s v : ℂ → ℝ} {z : ℂ}
    (hs : DifferentiableAt ℝ (fun w => (s w : ℂ)) z)
    (hv : DifferentiableAt ℝ (dz fun w => (v w : ℂ)) z) (hs0 : s z ≠ 0)
    (heq : 2 * (s z : ℂ) * dzbar (dz fun w => (v w : ℂ)) z
        + dz (fun w => (s w : ℂ)) z * dzbar (fun w => (v w : ℂ)) z
        + dzbar (fun w => (s w : ℂ)) z * dz (fun w => (v w : ℂ)) z = 0) :
    dzbar (fun w => (s w : ℂ) * dz (fun w => (v w : ℂ)) w) z =
      dzbar (fun w => (s w : ℂ)) z / (2 * s z) * ((s z : ℂ) * dz (fun w => (v w : ℂ)) z)
      - dz (fun w => (s w : ℂ)) z / (2 * s z) *
          conj ((s z : ℂ) * dz (fun w => (v w : ℂ)) z) := by
  rw [dzbar_mul hs hv, map_mul, Complex.conj_ofReal, ← dzbar_ofReal_eq_conj_dz]
  have hS : (s z : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hr : dzbar (fun w => (s w : ℂ)) z / (2 * s z) * ((s z : ℂ) * dz (fun w => (v w : ℂ)) z)
      - dz (fun w => (s w : ℂ)) z / (2 * s z) * ((s z : ℂ) * dzbar (fun w => (v w : ℂ)) z) =
      (dzbar (fun w => (s w : ℂ)) z * dz (fun w => (v w : ℂ)) z
        - dz (fun w => (s w : ℂ)) z * dzbar (fun w => (v w : ℂ)) z) / 2 := by
    field_simp
  rw [hr]
  linear_combination (1 / 2 : ℂ) * heq

/-- `‖∂̄s‖ = ‖∂s‖` for a real function `s`. -/
theorem norm_dzbar_ofReal (f : ℂ → ℝ) (z : ℂ) :
    ‖dzbar (fun w => (f w : ℂ)) z‖ = ‖dz (fun w => (f w : ℂ)) z‖ := by
  rw [dzbar_ofReal_eq_conj_dz, Complex.norm_conj]

/-- **The bound `|∂̄A| ≤ c |A|`** for the conductivity field `A = s v_z`, with
`c = ‖s_z‖ / s = ‖∇ log s‖ / 2`. -/
theorem norm_dzbar_conductivityField_le {s v : ℂ → ℝ} {z : ℂ}
    (hs : DifferentiableAt ℝ (fun w => (s w : ℂ)) z)
    (hv : DifferentiableAt ℝ (dz fun w => (v w : ℂ)) z) (hs0 : 0 < s z)
    (heq : 2 * (s z : ℂ) * dzbar (dz fun w => (v w : ℂ)) z
        + dz (fun w => (s w : ℂ)) z * dzbar (fun w => (v w : ℂ)) z
        + dzbar (fun w => (s w : ℂ)) z * dz (fun w => (v w : ℂ)) z = 0) :
    ‖dzbar (fun w => (s w : ℂ) * dz (fun w => (v w : ℂ)) w) z‖ ≤
      ‖dz (fun w => (s w : ℂ)) z‖ / s z * ‖(s z : ℂ) * dz (fun w => (v w : ℂ)) z‖ := by
  rw [dzbar_conductivityField hs hv hs0.ne' heq]
  set A := (s z : ℂ) * dz (fun w => (v w : ℂ)) z
  have h2 : ‖(2 * (s z : ℂ))‖ = 2 * s z := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]; norm_num
  calc _ ≤ ‖dzbar (fun w => (s w : ℂ)) z / (2 * s z) * A‖
        + ‖dz (fun w => (s w : ℂ)) z / (2 * s z) * conj A‖ := norm_sub_le _ _
    _ = ‖dz (fun w => (s w : ℂ)) z‖ / s z * ‖A‖ := by
      simp only [norm_mul, norm_div, Complex.norm_conj, norm_dzbar_ofReal, h2]
      field_simp
      ring

/-! ### Part 2: removing the twist -/

/-- `∂̄ (exp ∘ g) = exp g · ∂̄g`. -/
theorem wgb_dzbar_cexp_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    dzbar (fun w => cexp (g w)) z = cexp (g z) * dzbar g z := by
  have h := hg.hasFDerivAt.cexp
  have hfd : fderiv ℝ (fun w => cexp (g w)) z =
      wirtingerPartsCLM (cexp (g z) * dz g z) (cexp (g z) * dzbar g z) := by
    rw [h.fderiv]
    ext1 v
    simp only [smul_apply, fderiv_eq_wirtingerPartsCLM_dz_dzbar,
      wirtingerPartsCLM_apply, smul_eq_mul]
    ring
  exact (dz_dzbar_of_fderiv_eq hfd).2

theorem differentiableAt_cexp_neg {b : ℂ → ℂ} {z : ℂ} (hb : DifferentiableAt ℝ b z) :
    DifferentiableAt ℝ (fun w => cexp (-b w)) z :=
  hb.neg.cexp

/-- **Product rule for the twist**: `∂̄ (e^{-b} A) = e^{-b} (∂̄A - (∂̄b) A)`. -/
theorem dzbar_cexp_neg_mul {A b : ℂ → ℂ} {z : ℂ} (hA : DifferentiableAt ℝ A z)
    (hb : DifferentiableAt ℝ b z) :
    dzbar (fun w => cexp (-b w) * A w) z = cexp (-b z) * (dzbar A z - dzbar b z * A z) := by
  rw [dzbar_mul (differentiableAt_cexp_neg hb) hA,
    wgb_dzbar_cexp_comp (g := fun w => -b w) hb.neg]
  have hneg : dzbar (fun w => -b w) z = -dzbar b z := by
    have := dzbar_const_smul hb (-1)
    have e : ((-1 : ℂ) • b) = fun w => -b w := by funext w; simp
    rw [e] at this
    rw [this]; ring
  rw [hneg]
  ring

/-- **Twist removal, smooth case.** If `∂̄A = (∂̄b) A` on an open set `U`, with `A, b`
real-differentiable there, then `e^{-b} A` is holomorphic on `U`. -/
theorem differentiableOn_cexp_neg_mul {U : Set ℂ} {A b : ℂ → ℂ}
    (hA : ∀ z ∈ U, DifferentiableAt ℝ A z) (hb : ∀ z ∈ U, DifferentiableAt ℝ b z)
    (hα : ∀ z ∈ U, dzbar A z = dzbar b z * A z) :
    DifferentiableOn ℂ (fun w => cexp (-b w) * A w) U := by
  intro z hz
  have hd : DifferentiableAt ℝ (fun w => cexp (-b w) * A w) z :=
    (differentiableAt_cexp_neg (hb z hz)).mul (hA z hz)
  refine ((differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hd).2 ?_).differentiableWithinAt
  change dzbar (fun w => cexp (-b w) * A w) z = 0
  rw [dzbar_cexp_neg_mul (hA z hz) (hb z hz), hα z hz, sub_self, mul_zero]

/-- The regularized quotient `α_ε = d · conj a / (|a|² + ε² G)` (`d = ∂̄A`, `a = A`, `G > 0` the
metric weight). -/
def regularizedQuotient (d a : ℂ) (ε G : ℝ) : ℂ :=
  d * conj a / ((‖a‖ ^ 2 + ε ^ 2 * G : ℝ) : ℂ)

theorem regularizedQuotient_denom_pos {a : ℂ} {ε G : ℝ} (hε : 0 < ε) (hG : 0 < G) :
    0 < ‖a‖ ^ 2 + ε ^ 2 * G := by positivity

/-- `‖α_ε‖ ≤ c` when `‖∂̄A‖ ≤ c ‖A‖`. -/
theorem norm_regularizedQuotient_le {d a : ℂ} {c ε G : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hG : 0 < G) (hd : ‖d‖ ≤ c * ‖a‖) : ‖regularizedQuotient d a ε G‖ ≤ c := by
  have hQ := regularizedQuotient_denom_pos (a := a) hε hG
  rw [regularizedQuotient, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg hQ.le, div_le_iff₀ hQ]
  calc ‖d‖ * ‖a‖ ≤ c * ‖a‖ * ‖a‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = c * ‖a‖ ^ 2 := by ring
    _ ≤ c * (‖a‖ ^ 2 + ε ^ 2 * G) := by
      apply mul_le_mul_of_nonneg_left _ hc; nlinarith [sq_nonneg ε]

/-- `‖∂̄A - α_ε A‖ ≤ c ε √G / 2` when `‖∂̄A‖ ≤ c ‖A‖`. -/
theorem norm_sub_regularizedQuotient_mul_le {d a : ℂ} {c ε G : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hG : 0 < G) (hd : ‖d‖ ≤ c * ‖a‖) :
    ‖d - regularizedQuotient d a ε G * a‖ ≤ c * ε * Real.sqrt G / 2 := by
  have hQ := regularizedQuotient_denom_pos (a := a) hε hG
  have hQ' : ((‖a‖ ^ 2 + ε ^ 2 * G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hca : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he : d - regularizedQuotient d a ε G * a =
      d * ((ε ^ 2 * G : ℝ) : ℂ) / ((‖a‖ ^ 2 + ε ^ 2 * G : ℝ) : ℂ) := by
    rw [regularizedQuotient, eq_div_iff hQ', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hQ',
      mul_assoc d, hca]
    push_cast
    ring
  rw [he, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hQ.le, Real.norm_of_nonneg (by positivity), div_le_iff₀ hQ]
  set t := ε * Real.sqrt G with ht
  have hsG : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG.le
  have ht2 : ε ^ 2 * G = t ^ 2 := by rw [ht, mul_pow, hsG]
  rw [ht2]
  have hamgm : 2 * ‖a‖ * t ≤ ‖a‖ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (‖a‖ - t)]
  have ht0 : 0 ≤ t := by positivity
  calc ‖d‖ * t ^ 2 ≤ c * ‖a‖ * t ^ 2 := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = c * t * (2 * ‖a‖ * t) / 2 := by ring
    _ ≤ c * t * (‖a‖ ^ 2 + t ^ 2) / 2 := by gcongr
    _ = c * ε * Real.sqrt G / 2 * (‖a‖ ^ 2 + t ^ 2) := by rw [ht]; ring

/-! ### Morera: uniform limits with vanishing `∂̄` are holomorphic -/

/-- The integral of `h` around the boundary of the rectangle with corners `z, w`. -/
def rectBoundaryIntegral (h : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, h (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, h (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, h (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, h (z.re + y * I))

theorem mem_rectangle_iff {z w : ℂ} {x y : ℝ} :
    (x : ℂ) + y * I ∈ Rectangle z w ↔ x ∈ [[z.re, w.re]] ∧ y ∈ [[z.im, w.im]] := by
  simp [Rectangle, mem_reProdIm]

theorem intervalIntegrable_rect_re {h : ℂ → ℂ} {z w : ℂ} (hc : ContinuousOn h (Rectangle z w))
    {t : ℝ} (ht : t ∈ [[z.im, w.im]]) :
    IntervalIntegrable (fun x : ℝ => h (x + t * I)) volume z.re w.re := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hc.comp (by fun_prop) fun x hx => mem_rectangle_iff.2 ⟨hx, ht⟩

theorem intervalIntegrable_rect_im {h : ℂ → ℂ} {z w : ℂ} (hc : ContinuousOn h (Rectangle z w))
    {t : ℝ} (ht : t ∈ [[z.re, w.re]]) :
    IntervalIntegrable (fun y : ℝ => h (t + y * I)) volume z.im w.im := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hc.comp (by fun_prop) fun y hy => mem_rectangle_iff.2 ⟨ht, hy⟩

theorem rectBoundaryIntegral_sub {h₁ h₂ : ℂ → ℂ} {z w : ℂ}
    (h₁c : ContinuousOn h₁ (Rectangle z w)) (h₂c : ContinuousOn h₂ (Rectangle z w)) :
    rectBoundaryIntegral (fun ζ => h₁ ζ - h₂ ζ) z w =
      rectBoundaryIntegral h₁ z w - rectBoundaryIntegral h₂ z w := by
  have l1 := left_mem_uIcc (a := z.im) (b := w.im)
  have l2 := right_mem_uIcc (a := z.im) (b := w.im)
  have l3 := left_mem_uIcc (a := z.re) (b := w.re)
  have l4 := right_mem_uIcc (a := z.re) (b := w.re)
  simp only [rectBoundaryIntegral]
  rw [intervalIntegral.integral_sub (intervalIntegrable_rect_re h₁c l1)
      (intervalIntegrable_rect_re h₂c l1),
    intervalIntegral.integral_sub (intervalIntegrable_rect_re h₁c l2)
      (intervalIntegrable_rect_re h₂c l2),
    intervalIntegral.integral_sub (intervalIntegrable_rect_im h₁c l4)
      (intervalIntegrable_rect_im h₂c l4),
    intervalIntegral.integral_sub (intervalIntegrable_rect_im h₁c l3)
      (intervalIntegrable_rect_im h₂c l3)]
  simp only [smul_sub]
  abel

theorem norm_rectBoundaryIntegral_le {h : ℂ → ℂ} {z w : ℂ} {η : ℝ}
    (hb : ∀ ζ ∈ Rectangle z w, ‖h ζ‖ ≤ η) :
    ‖rectBoundaryIntegral h z w‖ ≤ 2 * η * |w.re - z.re| + 2 * η * |w.im - z.im| := by
  have l1 := left_mem_uIcc (a := z.im) (b := w.im)
  have l2 := right_mem_uIcc (a := z.im) (b := w.im)
  have l3 := left_mem_uIcc (a := z.re) (b := w.re)
  have l4 := right_mem_uIcc (a := z.re) (b := w.re)
  have hre : ∀ t ∈ [[z.im, w.im]], ‖∫ x : ℝ in z.re..w.re, h (x + t * I)‖ ≤ η * |w.re - z.re| :=
    fun t ht => intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hb _ (mem_rectangle_iff.2 ⟨uIoc_subset_uIcc hx, ht⟩)
  have him : ∀ t ∈ [[z.re, w.re]], ‖∫ y : ℝ in z.im..w.im, h (t + y * I)‖ ≤ η * |w.im - z.im| :=
    fun t ht => intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
      hb _ (mem_rectangle_iff.2 ⟨ht, uIoc_subset_uIcc hy⟩)
  have a1 := hre _ l1
  have a2 := hre _ l2
  have a3 := him _ l4
  have a4 := him _ l3
  simp only [rectBoundaryIntegral]
  calc _ ≤ ‖(∫ x : ℝ in z.re..w.re, h (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, h (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, h (w.re + y * I))‖ +
        ‖I • (∫ y : ℝ in z.im..w.im, h (z.re + y * I))‖ := norm_sub_le _ _
    _ ≤ ‖∫ x : ℝ in z.re..w.re, h (x + z.im * I)‖ + ‖∫ x : ℝ in z.re..w.re, h (x + w.im * I)‖ +
        ‖I • (∫ y : ℝ in z.im..w.im, h (w.re + y * I))‖ +
        ‖I • (∫ y : ℝ in z.im..w.im, h (z.re + y * I))‖ := by
      gcongr
      exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ _ := by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      linarith

/-- **Green's formula on a rectangle**: for `g` of class `C¹` near the rectangle, the boundary
integral equals `∫∫ 2 i ∂̄g`. -/
theorem rectBoundaryIntegral_eq_integral_dzbar {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ 1 g U) {z w : ℂ} (hR : Rectangle z w ⊆ U) :
    rectBoundaryIntegral g z w =
      ∫ x : ℝ in z.re..w.re, ∫ y : ℝ in z.im..w.im, (2 * I) * dzbar g (x + y * I) := by
  have hRc : ContinuousOn g ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := hg.continuousOn.mono hR
  have hfd : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have Hd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im),
      HasFDerivAt g (fderiv ℝ g x) x := by
    intro x hx
    rw [mem_reProdIm] at hx
    have hxR : x ∈ Rectangle z w := by
      rw [Rectangle, mem_reProdIm]
      exact ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
    exact ((hg.differentiableOn one_ne_zero x (hR hxR)).differentiableAt
      (hU.mem_nhds (hR hxR))).hasFDerivAt
  have Hi : IntegrableOn (fun x => I • fderiv ℝ g x 1 - fderiv ℝ g x I)
      ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    refine ContinuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc) ?_
    have hc1 : ContinuousOn (fun x => fderiv ℝ g x 1) U := hfd.clm_apply continuousOn_const
    have hcI : ContinuousOn (fun x => fderiv ℝ g x I) U := hfd.clm_apply continuousOn_const
    have hc : ContinuousOn (fun x => I • fderiv ℝ g x 1 - fderiv ℝ g x I) U := by
      simp only [smul_eq_mul]
      exact (continuousOn_const.mul hc1).sub hcI
    exact hc.mono hR
  rw [rectBoundaryIntegral,
    integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real g (fderiv ℝ g) z w hRc Hd Hi]
  refine intervalIntegral.integral_congr fun x _ => ?_
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
  simp only [dzbar, smul_eq_mul, map_one, Complex.conj_I]
  ring

/-- **Morera with vanishing `∂̄` in the limit** (the last clause of the paper's Lemma `local`, in
the form used in Lemma 7): if `C¹` functions `g n` converge uniformly on an open set `U` to `f`
and `∂̄ (g n)` tends uniformly to zero on `U`, then `f` is holomorphic on `U`. -/
theorem differentiableOn_of_tendstoUniformlyOn_dzbar {U : Set ℂ} (hU : IsOpen U)
    {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hg : ∀ n, ContDiffOn ℝ 1 (g n) U)
    (hconv : TendstoUniformlyOn g f atTop U)
    (hdbar : TendstoUniformlyOn (fun n => dzbar (g n)) (fun _ => 0) atTop U) :
    DifferentiableOn ℂ f U := by
  have hfc : ContinuousOn f U :=
    hconv.continuousOn (Frequently.of_forall fun n => (hg n).continuousOn)
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨?_, hfc⟩
  intro z w hR
  rw [eq_neg_iff_add_eq_zero, wedgeIntegral_add_wedgeIntegral_eq]
  change rectBoundaryIntegral f z w = 0
  set K : ℝ := 2 * |w.re - z.re| + 2 * |w.im - z.im| + 2 * (|w.im - z.im| * |w.re - z.re|)
  have hK : 0 ≤ K := by positivity
  have key : ∀ η > 0, ‖rectBoundaryIntegral f z w‖ ≤ η * K := by
    intro η hη
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hconv η hη).and
      (Metric.tendstoUniformlyOn_iff.1 hdbar η hη)).exists
    have hgc : ContinuousOn (g n) (Rectangle z w) := (hg n).continuousOn.mono hR
    have hsplit : rectBoundaryIntegral f z w =
        rectBoundaryIntegral (fun ζ => f ζ - g n ζ) z w + rectBoundaryIntegral (g n) z w := by
      rw [rectBoundaryIntegral_sub (hfc.mono hR) hgc]; ring
    have h1 : ‖rectBoundaryIntegral (fun ζ => f ζ - g n ζ) z w‖ ≤
        2 * η * |w.re - z.re| + 2 * η * |w.im - z.im| :=
      norm_rectBoundaryIntegral_le fun ζ hζ => by
        have := hn1 ζ (hR hζ); rw [dist_eq_norm] at this; exact this.le
    have h2 : ‖rectBoundaryIntegral (g n) z w‖ ≤ 2 * η * (|w.im - z.im| * |w.re - z.re|) := by
      rw [rectBoundaryIntegral_eq_integral_dzbar hU (hg n) hR]
      have hin : ∀ x ∈ Ι z.re w.re, ‖∫ y : ℝ in z.im..w.im, (2 * I) * dzbar (g n) (x + y * I)‖
          ≤ 2 * η * |w.im - z.im| := fun x hx =>
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
          have hm : (x : ℂ) + y * I ∈ U :=
            hR (mem_rectangle_iff.2 ⟨uIoc_subset_uIcc hx, uIoc_subset_uIcc hy⟩)
          have := hn2 _ hm
          rw [dist_comm, dist_zero_right] at this
          rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_two]
          linarith
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hin).trans_eq (by ring)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  by_contra hne
  have hpos : 0 < ‖rectBoundaryIntegral f z w‖ := norm_pos_iff.2 hne
  have := key (‖rectBoundaryIntegral f z w‖ / (K + 1)) (by positivity)
  have hlt : ‖rectBoundaryIntegral f z w‖ / (K + 1) * K < ‖rectBoundaryIntegral f z w‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### The conductivity equation in divergence form -/

theorem dz_eq_half_fderiv (F : ℂ → ℂ) (w : ℂ) :
    dz F w = (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I) := by
  simp [dz, wirtingerDeriv_apply]

theorem dzbar_eq_half_fderiv (F : ℂ → ℂ) (w : ℂ) :
    dzbar F w = (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 + I * fderiv ℝ F w I) := by
  simp [dzbar, conjWirtingerDeriv_apply]

/-- **`Δ = 4 ∂ ∂̄`**: for `F` of class `C²` at `z`, `4 ∂̄(∂F) = ΔF`. -/
theorem four_dzbar_dz_eq_laplacian {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    4 * dzbar (dz F) z = Δ F z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : ∀ u : ℂ, HasFDerivAt (fun w => fderiv ℝ F w u)
      ((fderiv ℝ (fderiv ℝ F) z).flip u) z := fun u => by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have hdzF : dz F = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I) := by
    funext w; exact dz_eq_half_fderiv F w
  have hG : HasFDerivAt (fun w => (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I))
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ F) z).flip 1 - I • (fderiv ℝ (fderiv ℝ F) z).flip I)) z :=
    (((hA 1).sub ((hA I).const_mul I)).const_mul (2 : ℂ)⁻¹)
  have hsym := hF.isSymmSndFDerivAt (by simp) 1 I
  rw [hdzF, dzbar_eq_half_fderiv, hG.fderiv, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_apply, sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hsym]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem fderiv_ofReal_comp_apply {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (u : ℂ) :
    fderiv ℝ (fun w => (f w : ℂ)) z u = (fderiv ℝ f z u : ℂ) := by
  have h : HasFDerivAt (fun w => (f w : ℂ)) (ofRealCLM.comp (fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- **The conductivity equation in Wirtinger form.** If `s` is differentiable and `v` is `C²` at
`z` (both real) and `div (s ∇v) = s Δv + ∇s · ∇v = 0` at `z`, then
`2 s v_{z z̄} + s_z v_{z̄} + s_{z̄} v_z = 0` at `z` (the hypothesis `heq` of
`dzbar_conductivityField`). -/
theorem conductivity_wirtinger_of_div {s v : ℂ → ℝ} {z : ℂ} (hs : DifferentiableAt ℝ s z)
    (hv : ContDiffAt ℝ 2 v z)
    (hdiv : s z * Δ v z + (fderiv ℝ s z 1 * fderiv ℝ v z 1 + fderiv ℝ s z I * fderiv ℝ v z I) = 0) :
    2 * (s z : ℂ) * dzbar (dz fun w => (v w : ℂ)) z
        + dz (fun w => (s w : ℂ)) z * dzbar (fun w => (v w : ℂ)) z
        + dzbar (fun w => (s w : ℂ)) z * dz (fun w => (v w : ℂ)) z = 0 := by
  have hV2 : ContDiffAt ℝ 2 (fun w => (v w : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z hv
  have hΔV : Δ (fun w => (v w : ℂ)) z = (Δ v z : ℂ) := by
    have := hv.laplacian_CLM_comp_left (l := ofRealCLM)
    exact this
  have h4 := four_dzbar_dz_eq_laplacian hV2
  rw [hΔV] at h4
  have hdV : dzbar (dz fun w => (v w : ℂ)) z = (Δ v z : ℂ) / 4 := by
    linear_combination h4 / 4
  have hvd : DifferentiableAt ℝ v z := hv.differentiableAt (by norm_num)
  rw [hdV]
  simp only [dz_eq_half_fderiv, dzbar_eq_half_fderiv, fderiv_ofReal_comp_apply hs,
    fderiv_ofReal_comp_apply hvd]
  have h := congrArg (fun r : ℝ => (r : ℂ)) hdiv
  push_cast at h
  linear_combination (1 / 2 : ℂ) * h -
    (1 / 2 : ℂ) * ((fderiv ℝ s z I : ℂ) * (fderiv ℝ v z I : ℂ)) * Complex.I_sq

theorem differentiableAt_dz_of_contDiffAt {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    DifferentiableAt ℝ (dz F) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdzF : dz F = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I) := by
    funext w; exact dz_eq_half_fderiv F w
  rw [hdzF]
  exact ((hD.clm_apply (differentiableAt_const _)).sub
    ((hD.clm_apply (differentiableAt_const _)).const_mul I)).const_mul _

/-- **Part 1 of Lemma 7 (planar core), divergence form.** For real `s > 0` differentiable and
`v` of class `C²` at `z` with `div (s ∇v) = 0` at `z`, the field `A = s v_z` satisfies
`∂̄A = (s_{z̄}/(2s)) A - (s_z/(2s)) conj A` and `‖∂̄A‖ ≤ (‖s_z‖ / s) ‖A‖` at `z`. -/
theorem conductivityField_of_div {s v : ℂ → ℝ} {z : ℂ} (hs : DifferentiableAt ℝ s z)
    (hv : ContDiffAt ℝ 2 v z) (hs0 : 0 < s z)
    (hdiv : s z * Δ v z + (fderiv ℝ s z 1 * fderiv ℝ v z 1 + fderiv ℝ s z I * fderiv ℝ v z I) = 0) :
    dzbar (fun w => (s w : ℂ) * dz (fun w => (v w : ℂ)) w) z =
      dzbar (fun w => (s w : ℂ)) z / (2 * s z) * ((s z : ℂ) * dz (fun w => (v w : ℂ)) z)
      - dz (fun w => (s w : ℂ)) z / (2 * s z) *
          conj ((s z : ℂ) * dz (fun w => (v w : ℂ)) z) ∧
    ‖dzbar (fun w => (s w : ℂ) * dz (fun w => (v w : ℂ)) w) z‖ ≤
      ‖dz (fun w => (s w : ℂ)) z‖ / s z * ‖(s z : ℂ) * dz (fun w => (v w : ℂ)) z‖ := by
  have hS : DifferentiableAt ℝ (fun w => (s w : ℂ)) z := ofRealCLM.differentiableAt.comp z hs
  have hV : DifferentiableAt ℝ (dz fun w => (v w : ℂ)) z :=
    differentiableAt_dz_of_contDiffAt (ofRealCLM.contDiff.contDiffAt.comp z hv)
  have heq := conductivity_wirtinger_of_div hs hv hdiv
  exact ⟨dzbar_conductivityField hS hV hs0.ne' heq, norm_dzbar_conductivityField_le hS hV hs0 heq⟩

/-- With a bounded metric weight `G ≤ Gmax`, `‖∂̄A - α_ε A‖ ≤ c ε √Gmax / 2`. -/
theorem norm_sub_regularizedQuotient_mul_le_of_le {d a : ℂ} {c ε G Gmax : ℝ} (hc : 0 ≤ c)
    (hε : 0 < ε) (hG : 0 < G) (hGm : G ≤ Gmax) (hd : ‖d‖ ≤ c * ‖a‖) :
    ‖d - regularizedQuotient d a ε G * a‖ ≤ c * ε * Real.sqrt Gmax / 2 :=
  (norm_sub_regularizedQuotient_mul_le hc hε hG hd).trans (by
    have := Real.sqrt_le_sqrt hGm
    have : 0 ≤ c * ε := by positivity
    gcongr)

theorem tendsto_regularizedError {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (c Gmax : ℝ) :
    Tendsto (fun n => c * ε n * Real.sqrt Gmax / 2) atTop (𝓝 0) := by
  have := ((hε.const_mul c).mul_const (Real.sqrt Gmax)).div_const 2
  simpa using this

end PLaplaceGenus

#print axioms PLaplaceGenus.dzbar_conductivityField
#print axioms PLaplaceGenus.norm_dzbar_conductivityField_le
#print axioms PLaplaceGenus.four_dzbar_dz_eq_laplacian
#print axioms PLaplaceGenus.conductivity_wirtinger_of_div
#print axioms PLaplaceGenus.conductivityField_of_div
#print axioms PLaplaceGenus.dzbar_cexp_neg_mul
#print axioms PLaplaceGenus.differentiableOn_cexp_neg_mul
#print axioms PLaplaceGenus.norm_regularizedQuotient_le
#print axioms PLaplaceGenus.norm_sub_regularizedQuotient_mul_le
#print axioms PLaplaceGenus.norm_sub_regularizedQuotient_mul_le_of_le
#print axioms PLaplaceGenus.tendsto_regularizedError
#print axioms PLaplaceGenus.rectBoundaryIntegral_eq_integral_dzbar
#print axioms PLaplaceGenus.differentiableOn_of_tendstoUniformlyOn_dzbar
