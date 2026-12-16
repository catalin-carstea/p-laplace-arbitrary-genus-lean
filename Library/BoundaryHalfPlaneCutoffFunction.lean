import BoundaryHalfPlaneCutoff
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

private def cutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private theorem cutoffBump_eq_one {x : ℝ} (hx : |x| ≤ 1) : cutoffBump x = 1 :=
  cutoffBump.one_of_mem_closedBall (by simpa [cutoffBump, Real.dist_eq] using hx)

private theorem cutoffBump_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : cutoffBump x = 0 :=
  cutoffBump.zero_of_le_dist (by simpa [cutoffBump, Real.dist_eq] using hx)

private theorem deriv_cutoffBump_eq_zero {x : ℝ} (hx : 2 < |x|) :
    deriv cutoffBump x = 0 := by
  have hEq : (cutoffBump : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_abs).mem_nhds (show x ∈ {z : ℝ | 2 < |z|} from hx)] with y hy
    exact cutoffBump_eq_zero (le_of_lt (show 2 < |y| from hy))
  rw [hEq.deriv_eq, deriv_const]

private theorem cutoffBump_deriv_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖deriv cutoffBump x‖ ≤ K := by
  have hC : Continuous (deriv cutoffBump) := cutoffBump.contDiff.continuous_deriv_one
  obtain ⟨K, hK⟩ := hC.bounded_above_of_compact_support cutoffBump.hasCompactSupport.deriv
  exact ⟨K, (norm_nonneg _).trans (hK 0), hK⟩

/-- Product cutoff with plateau `|T|, |S| ≤ R` and support in the
closed square of radius `2R`. Coordinates are normal first. -/
def halfPlaneCutoff (R : ℝ) (q : ℝ × ℝ) : ℝ :=
  cutoffBump (q.1 / R) * cutoffBump (q.2 / R)

theorem halfPlaneCutoff_nonneg (R : ℝ) (q : ℝ × ℝ) : 0 ≤ halfPlaneCutoff R q :=
  mul_nonneg cutoffBump.nonneg cutoffBump.nonneg

theorem halfPlaneCutoff_le_one (R : ℝ) (q : ℝ × ℝ) : halfPlaneCutoff R q ≤ 1 :=
  (mul_le_mul_of_nonneg_right cutoffBump.le_one cutoffBump.nonneg).trans (by simpa only [one_mul] using cutoffBump.le_one)

theorem halfPlaneCutoff_eq_one {R : ℝ} (hR : 0 < R) {q : ℝ × ℝ}
    (hT : |q.1| ≤ R) (hS : |q.2| ≤ R) : halfPlaneCutoff R q = 1 := by
  have h (x : ℝ) (hx : |x| ≤ R) : cutoffBump (x / R) = 1 :=
    cutoffBump_eq_one (by rwa [abs_div, abs_of_pos hR, div_le_one hR])
  rw [halfPlaneCutoff, h _ hT, h _ hS, one_mul]

theorem halfPlaneCutoff_eq_zero {R : ℝ} (hR : 0 < R) {q : ℝ × ℝ}
    (hout : 2 * R ≤ |q.1| ∨ 2 * R ≤ |q.2|) : halfPlaneCutoff R q = 0 := by
  have h (x : ℝ) (hx : 2 * R ≤ |x|) : cutoffBump (x / R) = 0 :=
    cutoffBump_eq_zero (by rwa [abs_div, abs_of_pos hR, le_div_iff₀ hR])
  rcases hout with hT | hS
  · rw [halfPlaneCutoff, h _ hT, zero_mul]
  · rw [halfPlaneCutoff, h _ hS, mul_zero]

theorem hasCompactSupport_halfPlaneCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (halfPlaneCutoff R) := by
  refine HasCompactSupport.intro ((isCompact_Icc (a := -(2 * R)) (b := 2 * R)).prod
      (isCompact_Icc (a := -(2 * R)) (b := 2 * R)))
    (fun q hq => halfPlaneCutoff_eq_zero hR ?_)
  by_contra! h
  rcases h with ⟨hT, hS⟩
  rw [abs_lt] at hT hS
  exact hq ⟨⟨hT.1.le, hT.2.le⟩, ⟨hS.1.le, hS.2.le⟩⟩

theorem contDiff_halfPlaneCutoff (R : ℝ) : ContDiff ℝ ∞ (halfPlaneCutoff R) := by
  have h : ContDiff ℝ ∞ (cutoffBump : ℝ → ℝ) := cutoffBump.contDiff
  unfold halfPlaneCutoff
  exact (h.comp (contDiff_fst.div_const _)).mul (h.comp (contDiff_snd.div_const _))

/-- Partial derivative of the product cutoff in the indicated direction. -/
def halfPlaneCutoffPartial (R : ℝ) (tangent : Bool) (q : ℝ × ℝ) : ℝ :=
  if tangent then cutoffBump (q.1 / R) * (deriv cutoffBump (q.2 / R) / R)
  else deriv cutoffBump (q.1 / R) / R * cutoffBump (q.2 / R)

theorem hasDerivAt_halfPlaneCutoff_tangent (R : ℝ) (T S : ℝ) :
    HasDerivAt (fun s => halfPlaneCutoff R (T, s)) (halfPlaneCutoffPartial R true (T, S)) S := by
  have hb := ((cutoffBump.contDiff : ContDiff ℝ 1 (cutoffBump : ℝ → ℝ)).differentiable one_ne_zero
    (S / R)).hasDerivAt
  have h := (hb.comp S ((hasDerivAt_id S).div_const R)).const_mul (cutoffBump (T / R))
  simpa only [halfPlaneCutoff, halfPlaneCutoffPartial, ite_true, Function.comp_def, id_eq, div_eq_mul_inv, one_mul]
    using h

theorem hasDerivAt_halfPlaneCutoff_inward (R : ℝ) (T S : ℝ) :
    HasDerivAt (fun t => halfPlaneCutoff R (t, S)) (halfPlaneCutoffPartial R false (T, S)) T := by
  have hb := ((cutoffBump.contDiff : ContDiff ℝ 1 (cutoffBump : ℝ → ℝ)).differentiable one_ne_zero
    (T / R)).hasDerivAt
  have h := (hb.comp T ((hasDerivAt_id T).div_const R)).mul_const (cutoffBump (S / R))
  simpa only [halfPlaneCutoff, halfPlaneCutoffPartial, Bool.false_eq_true, ite_false, Function.comp_def,
    id_eq, div_eq_mul_inv, one_mul] using h

theorem continuous_halfPlaneCutoffPartial (R : ℝ) (tangent : Bool) :
    Continuous (halfPlaneCutoffPartial R tangent) := by
  have h : Continuous (cutoffBump : ℝ → ℝ) := cutoffBump.continuous
  have hd : Continuous (deriv cutoffBump) := cutoffBump.contDiff.continuous_deriv_one
  cases tangent
  · exact ((hd.comp (continuous_fst.div_const R)).div_const R).mul
      (h.comp (continuous_snd.div_const R))
  · exact (h.comp (continuous_fst.div_const R)).mul
      ((hd.comp (continuous_snd.div_const R)).div_const R)

theorem halfPlaneCutoffPartial_eq_zero_of_plateau {R : ℝ} (hR : 0 < R) (tangent : Bool)
    {q : ℝ × ℝ} (hT : |q.1| < R) (hS : |q.2| < R) :
    halfPlaneCutoffPartial R tangent q = 0 := by
  obtain ⟨T, S⟩ := q
  cases tangent
  · have hl : (fun t => halfPlaneCutoff R (t, S)) =ᶠ[𝓝 T] (fun _ => 1) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hT] with t ht
      exact halfPlaneCutoff_eq_one hR (le_of_lt ht) hS.le
    rw [← (hasDerivAt_halfPlaneCutoff_inward R T S).deriv, hl.deriv_eq, deriv_const]
  · have hl : (fun s => halfPlaneCutoff R (T, s)) =ᶠ[𝓝 S] (fun _ => 1) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hS] with s hs
      exact halfPlaneCutoff_eq_one hR hT.le (le_of_lt hs)
    rw [← (hasDerivAt_halfPlaneCutoff_tangent R T S).deriv, hl.deriv_eq, deriv_const]

theorem halfPlaneCutoffPartial_eq_zero_above {R : ℝ} (hR : 0 < R) (tangent : Bool)
    {q : ℝ × ℝ} (hq : 3 * R ≤ q.1) : halfPlaneCutoffPartial R tangent q = 0 := by
  have hT : 2 < |q.1 / R| := by
    rw [abs_div, abs_of_pos hR, lt_div_iff₀ hR]
    linarith [le_abs_self q.1]
  cases tangent
  · simp [halfPlaneCutoffPartial, deriv_cutoffBump_eq_zero hT]
  · simp [halfPlaneCutoffPartial, cutoffBump_eq_zero hT.le]

theorem halfPlaneCutoffPartial_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃R : ℝ⦄, 0 < R → ∀ tangent q,
      ‖halfPlaneCutoffPartial R tangent q‖ ≤ K / R := by
  obtain ⟨K, hK, hbound⟩ := cutoffBump_deriv_bound
  refine ⟨K, hK, fun R hR tangent q => ?_⟩
  have h (x : ℝ) : ‖cutoffBump x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg cutoffBump.nonneg]
    exact cutoffBump.le_one
  have hd (x : ℝ) : ‖deriv cutoffBump (x / R) / R‖ ≤ K / R := by
    rw [norm_div, Real.norm_of_nonneg hR.le]
    exact div_le_div_of_nonneg_right (hbound _) hR.le
  cases tangent
  · simp only [halfPlaneCutoffPartial, Bool.false_eq_true, ite_false, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h _)).trans (hd _)
  · simp only [halfPlaneCutoffPartial, ite_true, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (hd _)

theorem halfPlaneCutoffPartial_error_integral_tendsto {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    (tangent : Bool) :
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)
    let E := fun R (q : ℝ × ℝ) => ‖(halfPlaneCutoffPartial R tangent q : ℂ) *
      halfPlaneExtension a b c g q.2 q.1‖ ^ (2 : ℕ)
    (∀ R > 0, Integrable (E R) μ) ∧ Tendsto (fun R => ∫ q, E R q ∂μ) atTop (𝓝 0) := by
  intro μ E
  obtain ⟨K, hK, hbound⟩ := halfPlaneCutoffPartial_bound
  have hb (R : ℝ) (hR : 0 < R) := halfPlaneExtension_multiplier_error (a := a) (b := b) hc hg hg₁ hg₂
    (show 0 ≤ 3 * R by positivity) (continuous_halfPlaneCutoffPartial R tangent).measurable
    (hbound hR tangent) (fun q hq => halfPlaneCutoffPartial_eq_zero_above hR tangent hq)
  refine ⟨fun R hR => (hb R hR).1, ?_⟩
  let C := ∫ ξ, ‖g ξ‖ ^ (2 : ℕ)
  have hu : Tendsto (fun R : ℝ => 3 * K ^ 2 * C / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun R => integral_nonneg (fun q => sq_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h := (hb R hR).2
  change (∫ q, E R q ∂μ) ≤ (K / R) ^ 2 * (3 * R * C) at h
  have hR' : R ≠ 0 := hR.ne'
  calc
    _ ≤ (K / R) ^ 2 * (3 * R * C) := h
    _ = _ := by field_simp

/-- The common mixed derivative of the product cutoff. -/
def halfPlaneCutoffMixedPartial (R : ℝ) (q : ℝ × ℝ) : ℝ :=
  (deriv cutoffBump (q.1 / R) / R) * (deriv cutoffBump (q.2 / R) / R)

theorem hasDerivAt_halfPlaneCutoffPartial_tangent_inward (R T S : ℝ) :
    HasDerivAt (fun t => halfPlaneCutoffPartial R true (t, S))
      (halfPlaneCutoffMixedPartial R (T, S)) T := by
  have hb := ((cutoffBump.contDiff : ContDiff ℝ 1 (cutoffBump : ℝ → ℝ)).differentiable
    one_ne_zero (T / R)).hasDerivAt
  have h := (hb.comp T ((hasDerivAt_id T).div_const R)).mul_const (deriv cutoffBump (S / R) / R)
  simpa only [halfPlaneCutoffPartial, halfPlaneCutoffMixedPartial, ite_true, Function.comp_def,
    id_eq, div_eq_mul_inv, one_mul] using h

theorem hasDerivAt_halfPlaneCutoffPartial_inward_tangent (R T S : ℝ) :
    HasDerivAt (fun s => halfPlaneCutoffPartial R false (T, s))
      (halfPlaneCutoffMixedPartial R (T, S)) S := by
  have hb := ((cutoffBump.contDiff : ContDiff ℝ 1 (cutoffBump : ℝ → ℝ)).differentiable
    one_ne_zero (S / R)).hasDerivAt
  have h := (hb.comp S ((hasDerivAt_id S).div_const R)).const_mul (deriv cutoffBump (T / R) / R)
  simpa only [halfPlaneCutoffPartial, halfPlaneCutoffMixedPartial, Bool.false_eq_true, ite_false,
    Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using h

theorem continuous_halfPlaneCutoffMixedPartial (R : ℝ) :
    Continuous (halfPlaneCutoffMixedPartial R) := by
  have hd : Continuous (deriv cutoffBump) := cutoffBump.contDiff.continuous_deriv_one
  exact ((hd.comp (continuous_fst.div_const R)).div_const R).mul
    ((hd.comp (continuous_snd.div_const R)).div_const R)

end PLaplaceGenus

#print axioms PLaplaceGenus.hasCompactSupport_halfPlaneCutoff
#print axioms PLaplaceGenus.halfPlaneCutoffPartial_eq_zero_of_plateau
#print axioms PLaplaceGenus.halfPlaneCutoffPartial_error_integral_tendsto
