import HolderPowerSeries
import HolderPositivePower
noncomputable section
open TauCeti Filter
open scoped NNReal Topology
namespace PLaplaceGenus
variable {X : Type*} [MetricSpace X] [Nonempty X] {α : ℝ≥0}
local notation "H" => HolderSpace α X ℝ

theorem exists_holder_rpow_analytic (f₀ : H) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x, m ≤ f₀ x) (b : ℝ) :
    ∃ F : H → H, AnalyticAt ℝ F f₀ ∧ ∀ᶠ f in 𝓝 f₀, ∀ x, F f x = (f x) ^ b := by
  obtain ⟨g, hg⟩ := exists_holder_rpow_positive f₀ hm hfm (-1)
  obtain ⟨p, hp⟩ := exists_holder_rpow_positive f₀ hm hfm b
  let u : H → H := fun f => g * (f - f₀)
  let F : H → H := fun f => p * holderRpow b (u f)
  have hu : AnalyticAt ℝ u f₀ := by
    dsimp [u]
    fun_prop
  have hu0 : u f₀ = 0 := by simp [u]
  have ha : AnalyticAt ℝ F f₀ := by
    dsimp [F]
    have hr : AnalyticAt ℝ (holderRpow (X := X) (α := α) b) (u f₀) := by
      rw [hu0]
      exact holderRpow_analyticAt b
    exact analyticAt_const.mul (hr.comp hu)
  refine ⟨F, ha, ?_⟩
  have hnear : ∀ᶠ f in 𝓝 f₀, ‖u f‖ < 1 := by
    have hc := hu.continuousAt
    have := hc.eventually (show {y : H | ‖y‖ < 1} ∈ 𝓝 (u f₀) by
      rw [hu0]
      exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp))
    exact this
  filter_upwards [hnear] with f hf x
  have hpos : 0 < f₀ x := hm.trans_le (hfm x)
  have heq : 1 + u f x = f x / f₀ x := by
    simp only [u, HolderSpace.mul_apply, HolderSpace.sub_apply, hg, Real.rpow_neg_one]
    field_simp
    ring
  change (p * holderRpow b (u f)) x = _
  have hq : 0 ≤ f x / f₀ x := by
    rw [← heq]
    have hb := HolderSpace.norm_apply_le (u f) x
    have habs : |u f x| < 1 := lt_of_le_of_lt (by simpa using hb) hf
    linarith [neg_abs_le (u f x)]
  rw [HolderSpace.mul_apply, hp, holderRpow_apply b (u f) hf x, heq, ← Real.mul_rpow (le_of_lt hpos) hq]
  congr 1
  field_simp
#print axioms exists_holder_rpow_analytic
end PLaplaceGenus
