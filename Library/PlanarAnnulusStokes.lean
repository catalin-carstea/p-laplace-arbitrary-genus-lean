import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
open Set MeasureTheory Complex TauCeti
open scoped Real ContDiff
namespace PLaplaceGenus
/-- A closed one-form has the same counterclockwise circulation on the two
circles bounding a regular annulus. In the Stokes boundary orientation, the
inner circle appears with the opposite sign. -/
theorem planar_annulus_circulation_eq
    {α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (z₀ : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hα : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 α z)
    (hclosed : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      extDeriv α z ![1, I] = 0) :
    (∫ θ in -Real.pi..Real.pi, α (circleMap z₀ b θ) (fun _ => circleMap 0 b θ * I)) =
      ∫ θ in -Real.pi..Real.pi, α (circleMap z₀ a θ) (fun _ => circleMap 0 a θ * I) := by
  have h := integral_extDeriv_annulus (F := ℝ) z₀ ha hab hα
  have hz : (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, extDeriv α z ![1, I]) = 0 := by
    apply integral_eq_zero_of_ae
    have hm : MeasurableSet {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
      exact ((isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)).inter
        (isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const)).measurableSet
    exact ae_restrict_of_forall_mem hm hclosed
  rw [hz] at h
  exact sub_eq_zero.mp h.symm

/-- A closed C¹ one-form on a disk has zero counterclockwise boundary circulation. -/
theorem planar_disk_circulation_eq_zero
    {α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (z₀ : ℂ) {b : ℝ}
    (hb : 0 ≤ b)
    (hα : ∀ z ∈ {z : ℂ | ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 α z)
    (hclosed : ∀ z ∈ {z : ℂ | ‖z - z₀‖ ≤ b}, extDeriv α z ![1, I] = 0) :
    (∫ θ in -Real.pi..Real.pi, α (circleMap z₀ b θ) (fun _ => circleMap 0 b θ * I)) = 0 := by
  have h := planar_annulus_circulation_eq (α := α) z₀ (a := 0) (b := b) le_rfl hb
    (fun z hz => hα z hz.2) (fun z hz => hclosed z hz.2)
  have hz : α z₀ (fun _ => 0) = 0 := (α z₀).map_zero
  simpa only [circleMap_zero_radius, Function.const_apply, zero_mul, hz, intervalIntegral.integral_zero] using h

/-- A cutoff which vanishes on the inner circle and equals one on the outer
circle converts its annular exterior-derivative integral into the positively
oriented outer circulation. This is the sign used for a deleted disk. -/
theorem planar_cutoff_annulus_integral
    {α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {ψ : ℂ → ℝ} (z₀ : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hα : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 α z)
    (hψ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ψ z)
    (hinner : ∀ θ, ψ (circleMap z₀ a θ) = 0)
    (houter : ∀ θ, ψ (circleMap z₀ b θ) = 1) :
    (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      extDeriv (fun z => ψ z • α z) z ![1, I]) =
      ∫ θ in -Real.pi..Real.pi, α (circleMap z₀ b θ) (fun _ => circleMap 0 b θ * I) := by
  have hη : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      ContDiffAt ℝ 1 (fun z => ψ z • α z) z := fun z hz => (hψ z hz).smul (hα z hz)
  have h := integral_extDeriv_annulus (F := ℝ) («ω» := fun z => ψ z • α z) z₀ ha hab hη
  simpa only [hinner, houter, one_smul, zero_smul, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    intervalIntegral.integral_zero, sub_zero] using h

/-- Construct a smooth puncture cutoff, zero on the inner disk and one
outside the outer disk. -/
theorem exists_smooth_puncture_cutoff (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ z, ‖z - z₀‖ ≤ a → ψ z = 0) ∧
      (∀ z, b ≤ ‖z - z₀‖ → ψ z = 1) := by
  let χ : ContDiffBump z₀ := ⟨(a + b) / 2, b, by linarith, by linarith⟩
  refine ⟨fun z => 1 - χ z, contDiff_const.sub χ.contDiff, ?_, ?_⟩
  · intro z hz
    have hχ : χ z = 1 := χ.one_of_mem_closedBall (by
      change dist z z₀ ≤ (a + b) / 2
      rw [dist_eq_norm]
      linarith)
    simp [hχ]
  · intro z hz
    have hχ : χ z = 0 := χ.zero_of_le_dist (by rwa [dist_eq_norm])
    simp [hχ]

#print axioms planar_annulus_circulation_eq
#print axioms planar_disk_circulation_eq_zero
#print axioms planar_cutoff_annulus_integral
#print axioms exists_smooth_puncture_cutoff
end PLaplaceGenus
