module

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Operator.Basic

namespace PLaplaceGenus

open Filter
open scoped Topology

/-- A near-minimizing family in the same convex set as a norm minimizer
converges to that minimizer in a uniformly convex target. The midpoint bound
records exactly the part of convex admissibility used by the proof. -/
public theorem tendsto_of_norm_near_minimum_midpoint
    {ι Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [UniformConvexSpace Z]
    {l : Filter ι} {g : ι → Z} {b : Z}
    (hNorm : ∀ a : ℝ, 0 < a → ∀ᶠ i in l, ‖g i‖ ≤ ‖b‖ + a)
    (hMid : ∀ᶠ i in l, ‖b‖ ≤ ‖(1 / 2 : ℝ) • (g i + b)‖) :
    Tendsto g l (𝓝 b) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  by_cases hb : b = 0
  · filter_upwards [hNorm (ε / 2) (by positivity)] with i hi
    simp only [hb, norm_zero, zero_add, dist_zero_right] at hi ⊢
    linarith
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let R := ‖b‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub Z
    (show 0 < ε / R by positivity)
  let a := min 1 (δ * ‖b‖ / 4)
  have ha : 0 < a := lt_min one_pos (by positivity)
  let r := ‖b‖ + a
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := add_le_add_right (min_le_left _ _) _
  have hrb : ‖b‖ ≤ r := le_add_of_nonneg_right ha.le
  filter_upwards [hNorm a ha, hMid] with i hi hm
  rw [dist_eq_norm]
  by_contra! hfar
  have hscaled (z : Z) (hz : ‖z‖ ≤ r) : ‖r⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact (div_le_one hr).2 hz
  have hdiff : ε / R ≤ ‖r⁻¹ • g i - r⁻¹ • b‖ := by
    rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left hε.le hr hrR).trans ((div_le_div_iff_of_pos_right hr).2 hfar)
  have hs := hUC (hscaled (g i) hi) (hscaled b hrb) hdiff
  rw [← smul_add, norm_smul_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,
    div_le_iff₀ hr] at hs
  rw [norm_smul_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hm
  have hδb := mul_le_mul_of_nonneg_left hrb hδ.le
  have ha' : a ≤ δ * ‖b‖ / 4 := min_le_right _ _
  dsimp [r] at hs hδb
  linarith

/-- The norm-minimizing gradient over trace fibers varies continuously when
a bounded linear right inverse of the trace map is available. -/
public theorem continuous_minimal_gradient
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [UniformConvexSpace Z]
    {tr : X →L[ℝ] Y} {R : Y →L[ℝ] X} (hR : ∀ y, tr (R y) = y) (A : X →L[ℝ] Z)
    {u : Y → X} (hu : ∀ y, tr (u y) = y)
    (hmin : ∀ y x, tr x = y → ‖A (u y)‖ ≤ ‖A x‖) :
    Continuous (fun y => A (u y)) := by
  apply continuous_iff_continuousAt.2
  intro f
  let v (y : Y) := u y - R (y - f)
  have htrv (y : Y) : tr (v y) = f := by simp [v, hu, hR]
  let q (y : Y) := A (R (y - f))
  have hq : Tendsto q (𝓝 f) (𝓝 0) := by
    have hqc : Continuous q := A.continuous.comp (R.continuous.comp (continuous_id.sub continuous_const))
    simpa [q] using hqc.tendsto f
  have hn (y : Y) : ‖A (v y)‖ ≤ ‖A (u f)‖ + 2 * ‖q y‖ := by
    have hc : tr (u f + R (y - f)) = y := by simp [hu, hR]
    have hm : ‖A (u y)‖ ≤ ‖A (u f)‖ + ‖q y‖ := calc
      _ ≤ ‖A (u f + R (y - f))‖ := hmin y _ hc
      _ ≤ _ := by
        rw [map_add]
        exact norm_add_le _ _
    have hsplit : A (v y) = A (u y) - q y := map_sub _ _ _
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  have hv : Tendsto (fun y => A (v y)) (𝓝 f) (𝓝 (A (u f))) := by
    apply tendsto_of_norm_near_minimum_midpoint
    · intro a ha
      have hqa := hq.eventually (Metric.ball_mem_nhds 0 (half_pos ha))
      filter_upwards [hqa] with y hy
      have hy' : ‖q y‖ < a / 2 := by simpa [Metric.mem_ball] using hy
      linarith [hn y]
    · refine Eventually.of_forall fun y => ?_
      have hc : tr ((1 / 2 : ℝ) • (v y + u f)) = f := by
        rw [map_smul, map_add, htrv, hu, ← two_smul ℝ f, smul_smul]
        norm_num
      simpa only [map_add, map_smul] using hmin f _ hc
  have hsum := hv.add hq
  rw [add_zero] at hsum
  exact hsum.congr fun y => by simp [v, q]

/-- A Poincaré estimate on the trace kernel also gives continuity of the
minimizing lift in the full space. -/
public theorem continuous_minimal_lift
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [UniformConvexSpace Z]
    {tr : X →L[ℝ] Y} {R : Y →L[ℝ] X} (hR : ∀ y, tr (R y) = y) (A : X →L[ℝ] Z)
    {u : Y → X} (hu : ∀ y, tr (u y) = y)
    (hmin : ∀ y x, tr x = y → ‖A (u y)‖ ≤ ‖A x‖)
    {C : ℝ} (hP : ∀ x, tr x = 0 → ‖x‖ ≤ C * ‖A x‖) :
    Continuous u := by
  have hGrad := continuous_minimal_gradient hR A hu hmin
  apply continuous_iff_continuousAt.2
  intro f
  let q (y : Y) := R (y - f)
  let w (y : Y) := u y - u f - q y
  have hq : Tendsto q (𝓝 f) (𝓝 0) := by
    have hqc : Continuous q := R.continuous.comp (continuous_id.sub continuous_const)
    simpa [q] using hqc.tendsto f
  have hker (y : Y) : tr (w y) = 0 := by simp [w, q, hu, hR]
  have hAq : Tendsto (fun y => A (q y)) (𝓝 f) (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using A.continuous.continuousAt.tendsto.comp hq
  have hAw : Tendsto (fun y => A (w y)) (𝓝 f) (𝓝 0) := by
    have h := ((hGrad.tendsto f).sub (tendsto_const_nhds (x := A (u f)))).sub hAq
    simpa only [sub_self, sub_zero, w, map_sub] using h
  have hw : Tendsto w (𝓝 f) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have h := (tendsto_const_nhds (x := C)).mul hAw.norm
    rw [norm_zero, mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) (fun y => hP (w y) (hker y))
  have hsum := (hw.add hq).add (tendsto_const_nhds (x := u f))
  rw [zero_add, zero_add] at hsum
  exact hsum.congr fun y => by simp [w]

end PLaplaceGenus
#print axioms PLaplaceGenus.tendsto_of_norm_near_minimum_midpoint
#print axioms PLaplaceGenus.continuous_minimal_gradient
#print axioms PLaplaceGenus.continuous_minimal_lift
