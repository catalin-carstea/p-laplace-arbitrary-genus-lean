import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Gunning–Narasimhan E3, input I2: the derivative near a pole

One-variable complex analysis for input **I2** (`HolOneFormZerosCompact`): the derivative of
a function with a pole at `z₀` is nonzero on a punctured neighbourhood of `z₀`.

* `eventually_deriv_ne_zero_of_analyticAt`: an analytic function with a zero at `z₀`, not
  identically zero near `z₀`, has nonvanishing derivative near `z₀` (off `z₀`).
* `eventually_hasDerivAt_ne_zero_of_order_neg`: a meromorphic function of negative order at
  `z₀` has a nonzero complex derivative at every point of a punctured neighbourhood of `z₀`
  (it is `1 / k` with `k` analytic, `k z₀ = 0`, `k ≢ 0`).
-/

noncomputable section
open Set Filter Topology Metric

namespace PLaplaceGenus.GNIntegrate.GNHolForm

/-- An analytic function with a zero at `z₀` which is not identically zero near `z₀` has
nonvanishing derivative on a punctured neighbourhood of `z₀`. -/
theorem eventually_deriv_ne_zero_of_analyticAt {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀)
    (h0 : h z₀ = 0) (hne : ∀ᶠ z in 𝓝[≠] z₀, h z ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, deriv h z ≠ 0 := by
  rcases hh.deriv.eventually_eq_zero_or_eventually_ne_zero with hd | hd
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and hh.eventually_analyticAt)
    have hconst : ∀ z ∈ ball z₀ r, h z = h z₀ := fun z hz =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
        (fun w hw => (hball w hw).2.differentiableAt.differentiableWithinAt)
        (fun w hw => (hball w hw).1) hz (mem_ball_self hr)
    have : ∀ᶠ z in 𝓝[≠] z₀, False := by
      filter_upwards [hne, nhdsWithin_le_nhds (ball_mem_nhds z₀ hr)] with z hz hzb
      exact hz (by rw [hconst z hzb, h0])
    obtain ⟨_, hF⟩ := this.exists
    exact hF
  · exact hd

/-- **The derivative near a pole.** A meromorphic function of negative order at `z₀` has a
nonzero complex derivative at every point of a punctured neighbourhood of `z₀`. -/
theorem eventually_hasDerivAt_ne_zero_of_order_neg {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : MeromorphicAt g z₀) (hn : meromorphicOrderAt g z₀ < 0) :
    ∀ᶠ z in 𝓝[≠] z₀, ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt g c z := by
  have htop : meromorphicOrderAt g z₀ ≠ ⊤ := ne_top_of_lt hn
  obtain ⟨u, hu, hu0, hgu⟩ := (meromorphicOrderAt_ne_top_iff hg).1 htop
  set n : ℤ := (meromorphicOrderAt g z₀).untop₀ with hn_def
  have hn' : n < 0 := by
    have h1 : ((n : ℤ) : WithTop ℤ) = meromorphicOrderAt g z₀ :=
      WithTop.coe_untop₀_of_ne_top htop
    rw [← h1] at hn
    exact_mod_cast hn
  set m : ℕ := (-n).toNat with hm_def
  have hm : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have hm1 : m ≠ 0 := by omega
  set k : ℂ → ℂ := fun z => (z - z₀) ^ m * (u z)⁻¹ with hk_def
  have hk : AnalyticAt ℂ k z₀ :=
    ((analyticAt_id.sub analyticAt_const).pow m).mul (hu.inv hu0)
  have hk0 : k z₀ = 0 := by simp [k, zero_pow hm1]
  have hune : ∀ᶠ z in 𝓝 z₀, u z ≠ 0 := hu.continuousAt.eventually_ne hu0
  have hkne : ∀ᶠ z in 𝓝[≠] z₀, k z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hune] with z hz hz'
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz)) (inv_ne_zero hz')
  have hgk : ∀ᶠ z in 𝓝[≠] z₀, g z = (k z)⁻¹ := by
    filter_upwards [hgu] with z hz
    rw [hz, smul_eq_mul]
    simp only [k, mul_inv, inv_inv]
    congr 1
    rw [← zpow_natCast, ← zpow_neg, hm, neg_neg]
  have hd := eventually_deriv_ne_zero_of_analyticAt hk hk0 hkne
  have hka : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ k z := nhdsWithin_le_nhds hk.eventually_analyticAt
  have hgk' : ∀ᶠ z in 𝓝[≠] z₀, g =ᶠ[𝓝 z] fun w => (k w)⁻¹ := by
    have h2 := eventually_eventually_nhdsWithin.2 hgk
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hz'
    rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hz')] at hz
  filter_upwards [hd, hka, hkne, hgk'] with z hz1 hz2 hz3 hz4
  exact ⟨-(deriv k z) / k z ^ 2, div_ne_zero (neg_ne_zero.mpr hz1) (pow_ne_zero _ hz3),
    (hz2.differentiableAt.hasDerivAt.inv hz3).congr_of_eventuallyEq hz4⟩

end PLaplaceGenus.GNIntegrate.GNHolForm

#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.eventually_deriv_ne_zero_of_analyticAt
#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.eventually_hasDerivAt_ne_zero_of_order_neg
