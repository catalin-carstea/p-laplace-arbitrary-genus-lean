import Proof.WolffCellNormalize
import Proof.LinearODEKernel

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

noncomputable def odeA {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  -(p * B12 hp s + deriv (B22 hp) s) / B22 hp s
noncomputable def odeB {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  -((p - 1) * B11 hp s + deriv (B12 hp) s) / B22 hp s

lemma cellOperator_expanded {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (s : ℝ) :
    cellOperator hp u s = B22 hp s * deriv (deriv u) s +
      (p * B12 hp s + deriv (B22 hp) s) * deriv u s +
      ((p - 1) * B11 hp s + deriv (B12 hp) s) * u s := by
  have hu₁ : DifferentiableAt ℝ u s := (hu.differentiable (by simp)) s
  have hu₂ : DifferentiableAt ℝ (deriv u) s := (((contDiff_infty_iff_deriv.mp hu).2).differentiable (by simp)) s
  have hb₁ : DifferentiableAt ℝ (B12 hp) s := ((B12_smooth hp).differentiable (by simp)) s
  have hb₂ : DifferentiableAt ℝ (B22 hp) s := ((B22_smooth hp).differentiable (by simp)) s
  change (p - 1) * (B11 hp s * u s + B12 hp s * deriv u s) +
    deriv ((B12 hp * u) + (B22 hp * deriv u)) s = _
  rw [deriv_add (hb₁.mul hu₁) (hb₂.mul hu₂), deriv_mul hb₁ hu₁, deriv_mul hb₂ hu₂]
  ring

lemma cellOperator_normal_ode {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hzero : ∀ s, cellOperator hp u s = 0) (s : ℝ) :
    deriv (deriv u) s = odeA hp s * deriv u s + odeB hp s * u s := by
  have h := hzero s
  rw [cellOperator_expanded hp u hu] at h
  have hb : B22 hp s ≠ 0 := (B22_pos hp s).ne'
  dsimp [odeA, odeB]
  field_simp
  linarith

/-- Every smooth homogeneous cell solution is a constant combination of the
explicit amplitude and translation modes. -/
theorem cellOperator_kernel_span {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hzero : ∀ s, cellOperator hp u s = 0) :
    ∃ c₁ c₂ : ℝ, ∀ s, u s = c₁ * profile hp s + c₂ * velocity hp s := by
  have hws : ContDiff ℝ (⊤ : ℕ∞) (profile hp) := (profile_smooth hp).of_le le_top
  have hvs : ContDiff ℝ (⊤ : ℕ∞) (velocity hp) := (velocity_smooth hp).of_le le_top
  have hwa : deriv (profile hp) = velocity hp := funext fun s => (profile_hasDerivAt hp s).deriv
  have hva : deriv (velocity hp) = acceleration hp := funext fun s => (velocity_hasDerivAt hp s).deriv
  have has : ContDiff ℝ (⊤ : ℕ∞) (acceleration hp) := by
    rw [← hva]
    exact (contDiff_infty_iff_deriv.mp hvs).2
  have hW (s : ℝ) : profile hp s * acceleration hp s - velocity hp s * velocity hp s ≠ 0 := by
    rw [← pow_two, profile_wronskian]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp.ne'))
      (pow_ne_zero _ (amplitude_pos hp s).ne')) (denom_pos hp _).ne'
  apply linearODE_fundamental_pair (odeA hp) (odeB hp) (profile hp) (velocity hp) u
    (velocity hp) (acceleration hp) (deriv u)
    (profile_hasDerivAt hp) (velocity_hasDerivAt hp)
    (fun t => ((hu.differentiable (by simp)) t).hasDerivAt) ?_ ?_ ?_ hW
  · intro t
    have h := cellOperator_normal_ode hp (profile hp) hws (cellOperator_profile hp) t
    rw [hwa, hva] at h
    rw [← h]
    exact velocity_hasDerivAt hp t
  · intro t
    have h := cellOperator_normal_ode hp (velocity hp) hvs (cellOperator_velocity hp) t
    rw [hva] at h
    rw [← h]
    exact ((has.differentiable (by simp)) t).hasDerivAt
  · intro t
    have h := cellOperator_normal_ode hp u hu hzero t
    rw [← h]
    exact ((((contDiff_infty_iff_deriv.mp hu).2).differentiable (by simp)) t).hasDerivAt

lemma cellPair_add_left {p : ℝ} (hp : 1 < p) {u v w : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    cellPair hp (u + v) w = cellPair hp u w + cellPair hp v w := by
  have hiu := cellPair_integrable hp hu hw
  have hiv := cellPair_integrable hp hv hw
  dsimp [cellPair]
  rw [← intervalIntegral.integral_add hiu hiv]
  apply intervalIntegral.integral_congr
  intro s _
  ring

/-- Both weighted moments kill the entire homogeneous kernel. -/
theorem normalized_kernel_eq_zero {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hzero : ∀ s, cellOperator hp u s = 0)
    (hw : cellPair hp u (profile hp) = 0) (hv : cellPair hp u (velocity hp) = 0) : u = 0 := by
  obtain ⟨a, b, hab⟩ := cellOperator_kernel_span hp u hu hzero
  let w := profile hp
  let v := velocity hp
  have hwc : Continuous w := (profile_smooth hp).continuous
  have hvc : Continuous v := (velocity_smooth hp).continuous
  have he : u = (fun s => a * w s) + (fun s => b * v s) := by
    funext s
    exact hab s
  change cellPair hp u w = 0 at hw
  change cellPair hp u v = 0 at hv
  rw [he, cellPair_add_left hp (u := fun s => a * w s) (v := fun s => b * v s) (continuous_const.mul hwc) (continuous_const.mul hvc) hwc,
    cellPair_const_mul_left, cellPair_const_mul_left] at hw
  rw [he, cellPair_add_left hp (u := fun s => a * w s) (v := fun s => b * v s) (continuous_const.mul hwc) (continuous_const.mul hvc) hvc,
    cellPair_const_mul_left, cellPair_const_mul_left] at hv
  have hsym : cellPair hp v w = cellPair hp w v := cellPair_symm hp v w
  rw [hsym] at hw
  have hdet : cellPair hp w w * cellPair hp v v - cellPair hp w v ^ 2 ≠ 0 := (gram_det_pos hp).ne'
  have ha : a = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hdet
    linear_combination cellPair hp v v * hw - cellPair hp w v * hv
  have hb : b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hdet
    linear_combination cellPair hp w w * hv - cellPair hp w v * hw
  rw [he, ha, hb]
  ext s
  simp

/-- Any two smooth solutions with identical forcing and both weighted
normalizations coincide. Periodicity is not needed for uniqueness. -/
theorem normalized_cell_solution_unique {p : ℝ} (hp : 1 < p) (u v F : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hue : ∀ s, cellOperator hp u s = F s) (hve : ∀ s, cellOperator hp v s = F s)
    (hu₁ : cellPair hp u (profile hp) = 0) (hu₂ : cellPair hp u (velocity hp) = 0)
    (hv₁ : cellPair hp v (profile hp) = 0) (hv₂ : cellPair hp v (velocity hp) = 0) : u = v := by
  have hz : u - v = 0 := by
    apply normalized_kernel_eq_zero hp (u - v) (hu.sub hv)
    · intro s
      rw [cellOperator_sub hp u v hu hv, hue, hve, sub_self]
    · rw [cellPair_sub_left hp hu.continuous hv.continuous (profile_smooth hp).continuous, hu₁, hv₁, sub_self]
    · rw [cellPair_sub_left hp hu.continuous hv.continuous (velocity_smooth hp).continuous, hu₂, hv₂, sub_self]
  exact sub_eq_zero.mp hz

/-- The smooth periodic solution with both weighted moments zero exists uniquely. -/
theorem existsUnique_normalized_periodic_cell_solution {p : ℝ} (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hper : Function.Periodic F (period p))
    (horth₁ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F s = 0)
    (horth₂ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F s = 0) :
    ∃! v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ Function.Periodic v (period p) ∧
      (∀ s, cellOperator hp v s = F s) ∧
      cellPair hp v (profile hp) = 0 ∧ cellPair hp v (velocity hp) = 0 := by
  obtain ⟨u, hu, hup, hsol, hw, hv⟩ := exists_normalized_periodic_cell_solution hp F hF hper horth₁ horth₂
  refine ⟨u, ⟨hu, hup, hsol, hw, hv⟩, ?_⟩
  rintro v ⟨hv', _, hve, hvw, hvv⟩
  exact normalized_cell_solution_unique hp v u F hv' hu hve hsol hvw hvv hw hv

#print axioms existsUnique_normalized_periodic_cell_solution
#print axioms normalized_cell_solution_unique
#print axioms normalized_kernel_eq_zero
#print axioms cellOperator_kernel_span
end PLaplaceGenus.Wolff
