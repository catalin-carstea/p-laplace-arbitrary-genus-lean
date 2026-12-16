module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Integration over a fixed compact interval preserves joint smoothness in
an arbitrary real normed parameter space. -/
theorem contDiff_unit_interval_integral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P × ℝ → ℝ) (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : P => ∫ t in (0 : ℝ)..1, H (x,t)) := by
  let B : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let g : P → ℝ → ℝ := fun x t => H (x, -t) * B t
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : P × ℝ => H (z.1, -z.2) * B z.2)
    exact (hH.comp (contDiff_fst.prodMk contDiff_snd.neg)).mul (B.contDiff.comp contDiff_snd)
  have hgs : ∀ x t, x ∈ (univ : Set P) → t ∉ Metric.closedBall (0 : ℝ) 3 → g x t = 0 := by
    intro x t _ ht
    have hh : 3 ≤ dist t (0 : ℝ) := by
      have ht' : ¬ dist t (0 : ℝ) ≤ 3 := ht
      linarith
    dsimp [g]
    rw [B.zero_of_le_dist hh, mul_zero]
  have hf : LocallyIntegrable (fun _ : ℝ => (1 : ℝ)) μ := continuous_const.locallyIntegrable
  have hconv := MeasureTheory.contDiffOn_convolution_right_with_param_comp
    (μ := μ) (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ) (s := (univ : Set P))
    (v := fun _ : P => (0 : ℝ)) contDiffOn_const (f := fun _ => (1 : ℝ)) (g := g)
    (k := Metric.closedBall (0 : ℝ) 3) isOpen_univ (isCompact_closedBall (0 : ℝ) 3) hgs hf hg.contDiffOn
  have hconv' : ContDiff ℝ (⊤ : ℕ∞) (fun x : P => convolution (fun _ : ℝ => (1 : ℝ)) (g x) (ContinuousLinearMap.mul ℝ ℝ) μ 0) :=
    contDiffOn_univ.mp hconv
  have he (x : P) : convolution (fun _ : ℝ => (1 : ℝ)) (g x) (ContinuousLinearMap.mul ℝ ℝ) μ 0 =
      ∫ t in (0 : ℝ)..1, H (x,t) := by
    rw [convolution_def, intervalIntegral.integral_of_le (by norm_num)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hB : B (-t) = 1 := by
      apply B.one_of_mem_closedBall
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    simp [g, hB]
  have heq : (fun x : P => convolution (fun _ : ℝ => (1 : ℝ)) (g x) (ContinuousLinearMap.mul ℝ ℝ) μ 0) =
      (fun x => ∫ t in (0 : ℝ)..1, H (x,t)) := funext he
  rwa [← heq]

/-- A jointly smooth integrand has a jointly smooth primitive with a moving
upper endpoint, including negative endpoints. -/
theorem contDiff_joint_primitive {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P × ℝ → ℝ) (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : P × ℝ => ∫ t in (0 : ℝ)..z.2, H (z.1,t)) := by
  let G : (P × ℝ) × ℝ → ℝ := fun z => H (z.1.1, z.1.2 * z.2)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    dsimp [G]
    exact hH.comp ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
  have hi := contDiff_unit_interval_integral G hG
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z : P × ℝ => z.2 * ∫ t in (0 : ℝ)..1, G (z,t)) := contDiff_snd.mul hi
  have he (z : P × ℝ) : z.2 * (∫ t in (0 : ℝ)..1, G (z,t)) = ∫ t in (0 : ℝ)..z.2, H (z.1,t) := by
    have hc : Continuous (fun t => H (z.1,t)) := hH.continuous.comp (continuous_const.prodMk continuous_id)
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ => z.2 * t) (f' := fun _ => z.2) (g := fun t => H (z.1,t))
      (fun t _ => by simpa using (hasDerivAt_id t).const_mul z.2) continuousOn_const hc
    simp only [Function.comp_apply, mul_zero, mul_one] at hsub
    rw [← hsub]
    dsimp [G]
    rw [intervalIntegral.integral_mul_const]
    ring
  have heq : (fun z : P × ℝ => z.2 * ∫ t in (0 : ℝ)..1, G (z,t)) =
      (fun z : P × ℝ => ∫ t in (0 : ℝ)..z.2, H (z.1,t)) := funext he
  rwa [← heq]

#print axioms contDiff_joint_primitive
#print axioms contDiff_unit_interval_integral
end PLaplaceGenus.Wolff

end
