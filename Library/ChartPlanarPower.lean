import ChartPlanarLocal
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The normal-form condition for the phase `(h - c₀)^D`

* `critOrderLE_pow_sub_of_simple` : at a simple `c₀`-point of `h` (`h z = c₀`, `h' z ≠ 0`) the phase
  `(h - c₀)^D` has a critical point of order exactly `D`.
* `critOrderLE_pow_sub_of_ne` : off the `c₀`-points, `(h - c₀)^D` inherits the normal form of `h`.
-/

open Set Filter Function Complex Metric
open scoped Topology

noncomputable section

namespace PLaplaceGenus

namespace DegeneratePhase

theorem deriv_pow_sub {h : ℂ → ℂ} {u c₀ : ℂ} (D : ℕ) (hh : DifferentiableAt ℂ h u) :
    deriv (fun v => (h v - c₀) ^ D) u = D * (h u - c₀) ^ (D - 1) * deriv h u :=
  ((hh.hasDerivAt.sub_const c₀).pow D).deriv

theorem deriv_pow_sub_eventually {h : ℂ → ℂ} {z c₀ : ℂ} (D : ℕ) (hh : AnalyticAt ℂ h z) :
    deriv (fun v => (h v - c₀) ^ D) =ᶠ[𝓝 z] fun u => D * (h u - c₀) ^ (D - 1) * deriv h u :=
  hh.eventually_analyticAt.mono fun _ hu => deriv_pow_sub D hu.differentiableAt

/-- At a simple `c₀`-point the phase `(h - c₀)^D` has a critical point of order `D`. -/
theorem critOrderLE_pow_sub_of_simple {h : ℂ → ℂ} {z c₀ : ℂ} {D : ℕ} (hD : 1 ≤ D)
    (hh : AnalyticAt ℂ h z) (hz : h z = c₀) (hd : deriv h z ≠ 0) :
    CritOrderLE (fun v => (h v - c₀) ^ D) z D := by
  obtain ⟨s, hs, hsa⟩ := hh.exists_mem_nhds_analyticOnNhd
  have hk : AnalyticAt ℂ (dslope h z) z :=
    (((differentiableOn_dslope hs).2 hsa.differentiableOn)).analyticAt hs
  have hfac : ∀ u, h u - c₀ = (u - z) * dslope h z u := fun u => by
    rw [← hz, ← sub_smul_dslope h z u, smul_eq_mul]
  refine ⟨D - 1, by
      have : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub hD]; simp
      rw [this]; linarith,
    fun u => D * dslope h z u ^ (D - 1) * deriv h u, ?_, ?_, ?_⟩
  · exact (analyticAt_const.mul (hk.pow _)).mul hh.deriv
  · show (D : ℂ) * dslope h z z ^ (D - 1) * deriv h z ≠ 0
    rw [dslope_same]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (by omega : D ≠ 0)) (pow_ne_zero _ hd)) hd
  · refine (deriv_pow_sub_eventually (c₀ := c₀) D hh).mono fun u hu => ?_
    rw [hu]
    beta_reduce
    rw [hfac u, mul_pow]
    ring

/-- Off the `c₀`-points, the phase `(h - c₀)^D` inherits the normal form of `h`. -/
theorem critOrderLE_pow_sub_of_ne {h : ℂ → ℂ} {z c₀ : ℂ} {D : ℕ} (hD : 1 ≤ D)
    (hh : AnalyticAt ℂ h z) (hz : h z ≠ c₀) (hcrit : CritOrderLE h z D) :
    CritOrderLE (fun v => (h v - c₀) ^ D) z D := by
  obtain ⟨m, hm, g, hg, hg0, hψ⟩ := hcrit
  refine ⟨m, hm, fun u => D * (h u - c₀) ^ (D - 1) * g u, ?_, ?_, ?_⟩
  · exact (analyticAt_const.mul ((hh.sub analyticAt_const).pow _)).mul hg
  · exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (by omega : D ≠ 0))
      (pow_ne_zero _ (sub_ne_zero.2 hz))) hg0
  · refine ((deriv_pow_sub_eventually (c₀ := c₀) D hh).and hψ).mono fun u hu => ?_
    rw [hu.1]
    beta_reduce
    rw [hu.2]
    ring

end DegeneratePhase

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.critOrderLE_pow_sub_of_simple
#print axioms PLaplaceGenus.DegeneratePhase.critOrderLE_pow_sub_of_ne
