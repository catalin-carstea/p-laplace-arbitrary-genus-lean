import Proof.InteriorAnalyticSupplement.TauCeti.Analysis.Holder.Algebra
import Mathlib.Analysis.Analytic.Binomial

noncomputable section
open TauCeti
open scoped NNReal Topology

namespace PLaplaceGenus

variable {X : Type*} [MetricSpace X] [Nonempty X] {α : ℝ≥0}

local notation "H" => HolderSpace α X ℝ

/-- The binomial series of the real Hölder algebra. -/
private def holderRpowSeries (b : ℝ) : FormalMultilinearSeries ℝ H H :=
  binomialSeries H b

/-- The real-power map based at the constant one. -/
def holderRpow (b : ℝ) : H → H := (holderRpowSeries b).sum

private theorem holderRpow_radius (b : ℝ) : 1 ≤ (holderRpowSeries (X := X) (α := α) b).radius := by
  have heq : (holderRpowSeries (X := X) (α := α) b).radius =
      (binomialSeries ℝ b).radius := by
    unfold holderRpowSeries FormalMultilinearSeries.radius
    simp only [binomialSeries, FormalMultilinearSeries.ofScalars_norm]
  rw [heq]
  exact binomialSeries_radius_ge_one

theorem holderRpow_analyticAt (b : ℝ) :
    AnalyticAt ℝ (holderRpow (X := X) (α := α) b) 0 := by
  apply (FormalMultilinearSeries.hasFPowerSeriesOnBall
    (holderRpowSeries (X := X) (α := α) b) (lt_of_lt_of_le zero_lt_one (holderRpow_radius b))).analyticAt

omit [Nonempty X] in
private theorem eval_series_term (b : ℝ) (h : H) (x : X) (n : ℕ) :
    (holderRpowSeries (X := X) (α := α) b n (fun _ => h)) x =
      binomialSeries ℝ b n (fun _ => h x) := by
  rw [holderRpowSeries, binomialSeries, binomialSeries]
  rw [FormalMultilinearSeries.ofScalars_apply_eq,
    FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [HolderSpace.smul_apply, HolderSpace.pow_apply, smul_eq_mul]


private theorem holderRpow_enorm_lt (b : ℝ) (h : H) (hh : ‖h‖ < 1) :
    ‖h‖ₑ < (holderRpowSeries (X := X) (α := α) b).radius := by
  apply lt_of_lt_of_le _ (holderRpow_radius b)
  rw [← ofReal_norm, ENNReal.ofReal_lt_one]
  exact hh

omit [Nonempty X] in
private theorem holderRpow_point_enorm_lt (h : H) (hh : ‖h‖ < 1) (x : X) :
    ‖h x‖ₑ < 1 := by
  rw [← ofReal_norm, ENNReal.ofReal_lt_one]
  exact lt_of_le_of_lt (HolderSpace.norm_apply_le h x) hh

private theorem holderRpow_eval_sum (b : ℝ) (h : H) (hh : ‖h‖ < 1) (x : X) :
    HasSum (fun n => binomialSeries ℝ b n (fun _ => h x)) (holderRpow b h x) := by
  have hs : HasSum (fun n => holderRpowSeries (X := X) (α := α) b n (fun _ => h))
      (holderRpow b h) :=
    (holderRpowSeries b).hasSum (by simpa only [Metric.mem_eball, edist_zero_right] using holderRpow_enorm_lt b h hh)
  have he := (HolderSpace.evalCLM (α := α) (Y := ℝ) x).hasSum hs
  simp only [HolderSpace.evalCLM_apply] at he
  convert he using 1
  funext n
  exact (eval_series_term b h x n).symm

theorem holderRpow_apply (b : ℝ) (h : H) (hh : ‖h‖ < 1) (x : X) :
    holderRpow b h x = (1 + h x) ^ b := by
  have hr := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := b)).hasSum
    (by simpa only [Metric.mem_eball, edist_zero_right] using holderRpow_point_enorm_lt h hh x)
  exact (holderRpow_eval_sum b h hh x).unique (by simpa using hr)

end PLaplaceGenus

#print axioms PLaplaceGenus.holderRpow_analyticAt
#print axioms PLaplaceGenus.holderRpow_apply
