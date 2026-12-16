import BoundarySignTest
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Transfer of a holomorphic trace: the chart-local boundary claim (Lemma 9)

Chart-local core of the claim `(⋆₂dh)|∂ = dw|∂` in the proof of Lemma 9
("Transfer of a holomorphic trace"), paragraphs 2–4.

Setting: one boundary chart of surface 2, written as the half-strip
`[a,b] × [0,η]` of `boundary_oscillation_deriv_nonneg`, with boundary parameter
`x` on the face `y = 0`.  The analytic inputs are abstract:

* `w` : the imaginary part of the boundary trace of `F` (in the parameter `x`);
* `ht` : a primitive along the boundary of `⋆₂dh`, i.e. `HasDerivAt ht (starDh x) x`;
* `b₀` : the tangential derivative `d_∂F` in the parameter `x`;
* for each sign `ε ∈ {1, -1}` the chart coefficients `β ε t` of the forms
  `B_t = (εt)⁻¹ e^{-εtH} A₂` with (i) the uniform bound on `B_t` and on the
  `dB_t`-quantity of `boundary_oscillation_deriv_nonneg` and (ii) the boundary
  asymptotics `B_t|∂ = e^{iεt(w - ht)} (b₀ + o(1))`.

Main results:

* `boundary_phase_deriv_eq_zero` : both signs of the one-sided lemma give
  `θ' = 0` wherever `b₀ ≠ 0`.
* `deriv_eq_zero_of_dense_good` : continuity extends this to the whole segment
  when the good points are dense.
* `dense_deriv_ne_zero_comp` : for `F` analytic on a connected open set,
  nonconstant (`deriv F ≠ 0` somewhere), and a continuous boundary curve `γ`
  injective on the segment, the points with `deriv F (γ x) ≠ 0` are dense.
* `holomorphicTrace_boundary_claim_chart` : the chart-local claim
  `deriv w = starDh` on `[a,b]`, i.e. `dw|∂ = (⋆₂dh)|∂`.
* `holomorphicTrace_boundary_claim_chart_of_analytic` : the same with the
  density hypothesis discharged by the analytic extension of `F`.
-/

namespace PLaplaceGenus

open Set Filter Topology Complex

/-- **Two-sided boundary oscillation.** If the boundary asymptotics hold with
both phases `e^{±itθ}`, then `θ' = 0` wherever `b₀ ≠ 0`. -/
theorem boundary_phase_deriv_eq_zero
    {a b η C : ℝ} (hη : 0 < η)
    {μ : ℝ × ℝ → ℂ} (hμ : ContDiff ℝ 1 μ) (hμim : ∀ x ∈ Icc a b, 0 < (μ (x, 0)).im)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) {b₀ : ℝ → ℂ} (hb₀ : Continuous b₀)
    {β : ℝ → ℝ → ℝ × ℝ → ℂ} (hβ : ∀ ε t, ContDiff ℝ 1 (β ε t))
    (hbound : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
      ‖β ε t p‖ ≤ C ∧
        ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤ C)
    (hbdry : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖β ε t (x, 0) - cexp (I * ε * t * θ x) * b₀ x‖ ≤ δ) :
    ∀ x ∈ Ioo a b, b₀ x ≠ 0 → deriv θ x = 0 := by
  intro x hx hb
  have hpos := boundary_oscillation_deriv_nonneg hη hμ hμim hθ hb₀ (hβ 1)
    (hbound 1 (Or.inl rfl))
    (fun δ hδ => (hbdry 1 (Or.inl rfl) δ hδ).mono fun t ht y hy => by
      simpa using ht y hy) x hx hb
  have hθn : ContDiff ℝ 2 (fun y => -θ y) := hθ.neg
  have hneg := boundary_oscillation_deriv_nonneg hη hμ hμim hθn hb₀ (hβ (-1))
    (hbound (-1) (Or.inr rfl))
    (fun δ hδ => (hbdry (-1) (Or.inr rfl) δ hδ).mono fun t ht y hy => by
      have h := ht y hy
      have e : I * ((-1 : ℝ) : ℂ) * (t : ℂ) * (θ y : ℂ) =
          I * (t : ℂ) * (((fun y => -θ y) y : ℝ) : ℂ) := by push_cast; ring
      rwa [e] at h) x hx hb
  rw [deriv.fun_neg] at hneg
  linarith

/-- Continuity step: if `θ' = 0` at a dense set of points of `(a,b)`, then
`θ' = 0` on `[a,b]`. -/
theorem deriv_eq_zero_of_dense_good {a b : ℝ} (hab : a < b) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) {G : Set ℝ} (hG : Ioo a b ⊆ closure G)
    (hzero : ∀ x ∈ G, deriv θ x = 0) : ∀ x ∈ Icc a b, deriv θ x = 0 := by
  have hc : Continuous (deriv θ) := hθ.continuous_deriv le_rfl
  have hcl : IsClosed {x | deriv θ x = 0} := isClosed_eq hc continuous_const
  have h1 : closure G ⊆ {x | deriv θ x = 0} := hcl.closure_subset_iff.2 hzero
  have h2 : Icc a b ⊆ {x | deriv θ x = 0} := by
    rw [← closure_Ioo hab.ne]
    exact hcl.closure_subset_iff.2 (hG.trans h1)
  exact fun x hx => h2 hx

/-- **Isolated tangential zeros.** Let `F` be analytic on a connected open
set `U` with `deriv F` not identically zero there, and let `γ` be a continuous
boundary curve with values in `U`, injective on `(a,b)`. Then the points of
`(a,b)` where `deriv F (γ x) ≠ 0` are dense in `(a,b)`. -/
theorem dense_deriv_ne_zero_comp {U : Set ℂ} (hU : IsPreconnected U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) (hnc : ∃ z ∈ U, deriv F z ≠ 0)
    {a b : ℝ} {γ : ℝ → ℂ} (hγ : Continuous γ) (hγU : ∀ x ∈ Ioo a b, γ x ∈ U)
    (hγinj : InjOn γ (Ioo a b)) :
    Ioo a b ⊆ closure {x ∈ Ioo a b | deriv F (γ x) ≠ 0} := by
  intro x₀ hx₀
  by_contra hcl
  rw [mem_closure_iff_nhds] at hcl
  push Not at hcl
  obtain ⟨V, hV, hVe⟩ := hcl
  -- `deriv F ∘ γ` vanishes near `x₀`
  have hev : ∀ᶠ x in 𝓝 x₀, deriv F (γ x) = 0 := by
    filter_upwards [hV, Ioo_mem_nhds hx₀.1 hx₀.2] with x hxV hxI
    by_contra hne
    exact (Set.eq_empty_iff_forall_notMem.1 hVe) x ⟨hxV, hxI, hne⟩
  -- hence `deriv F` vanishes frequently near `γ x₀`
  have hfreq : ∃ᶠ z in 𝓝[≠] (γ x₀), deriv F z = 0 := by
    intro hne
    have htend : Tendsto γ (𝓝[≠] x₀) (𝓝[≠] (γ x₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hγ.continuousAt.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)] with x hx hxI
      exact fun h => hx (hγinj hxI hx₀ h)
    have h1 : ∀ᶠ x in 𝓝[≠] x₀, deriv F (γ x) ≠ 0 := htend.eventually hne
    have h2 : ∀ᶠ x in 𝓝[≠] x₀, deriv F (γ x) = 0 := nhdsWithin_le_nhds hev
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact hx1 hx2
  have hzero := hF.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero hU (hγU x₀ hx₀) hfreq
  obtain ⟨z, hz, hz0⟩ := hnc
  exact hz0 (hzero hz)

/-- From `θ' = 0` to the claim: with `θ = w - ht` and `ht` a primitive of
`⋆₂dh` along the boundary, `θ' = 0` gives `dw|∂ = (⋆₂dh)|∂`. -/
theorem deriv_eq_star_of_phase {w ht starDh : ℝ → ℝ} {x : ℝ}
    (hw : DifferentiableAt ℝ w x) (hht : HasDerivAt ht (starDh x) x)
    (hθ : deriv (fun y => w y - ht y) x = 0) : deriv w x = starDh x := by
  rw [deriv_fun_sub hw hht.differentiableAt, hht.deriv] at hθ
  linarith

/-- **Chart-local claim of Lemma 9.** In a boundary half-strip chart of
surface 2, with `B_t` bounded together with `dB_t` and with boundary values
`e^{iεt(w - ht)} (d_∂F + o(1))` for both signs `ε = ±1`, and with the
non-vanishing points of `d_∂F` dense, we get `dw|∂ = (⋆₂dh)|∂` on the whole
boundary segment. -/
theorem holomorphicTrace_boundary_claim_chart
    {a b η C : ℝ} (hab : a < b) (hη : 0 < η)
    {μ : ℝ × ℝ → ℂ} (hμ : ContDiff ℝ 1 μ) (hμim : ∀ x ∈ Icc a b, 0 < (μ (x, 0)).im)
    {w ht starDh : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hht : ContDiff ℝ 2 ht)
    (hstar : ∀ x ∈ Icc a b, HasDerivAt ht (starDh x) x)
    {b₀ : ℝ → ℂ} (hb₀ : Continuous b₀)
    (hgood : Ioo a b ⊆ closure {x ∈ Ioo a b | b₀ x ≠ 0})
    {β : ℝ → ℝ → ℝ × ℝ → ℂ} (hβ : ∀ ε t, ContDiff ℝ 1 (β ε t))
    (hbound : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
      ‖β ε t p‖ ≤ C ∧
        ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤ C)
    (hbdry : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖β ε t (x, 0) - cexp (I * ε * t * ((w x - ht x : ℝ) : ℂ)) * b₀ x‖ ≤ δ) :
    ∀ x ∈ Icc a b, deriv w x = starDh x := by
  have hθ : ContDiff ℝ 2 (fun y => w y - ht y) := hw.sub hht
  have hgoodzero := boundary_phase_deriv_eq_zero (θ := fun y => w y - ht y) hη hμ hμim hθ hb₀
    hβ hbound hbdry
  have hall := deriv_eq_zero_of_dense_good hab (hθ.of_le (by norm_num)) hgood
    (fun x hx => hgoodzero x hx.1 hx.2)
  intro x hx
  exact deriv_eq_star_of_phase ((hw.differentiable (by norm_num)) x) (hstar x hx) (hall x hx)

/-- **Chart-local claim of Lemma 9, analytic form.** As
`holomorphicTrace_boundary_claim_chart`, with the density of good points
derived from the holomorphic extension: `F` is analytic on a connected open
neighbourhood `U` of the boundary arc (in a chart of surface 1), nonconstant,
the arc is `γ` (continuous, injective), and `d_∂F` vanishes only where the
complex derivative `deriv F (γ x)` does (true since `γ' ≠ 0`). -/
theorem holomorphicTrace_boundary_claim_chart_of_analytic
    {a b η C : ℝ} (hab : a < b) (hη : 0 < η)
    {μ : ℝ × ℝ → ℂ} (hμ : ContDiff ℝ 1 μ) (hμim : ∀ x ∈ Icc a b, 0 < (μ (x, 0)).im)
    {w ht starDh : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hht : ContDiff ℝ 2 ht)
    (hstar : ∀ x ∈ Icc a b, HasDerivAt ht (starDh x) x)
    {U : Set ℂ} (hU : IsPreconnected U)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) (hnc : ∃ z ∈ U, deriv F z ≠ 0)
    {γ : ℝ → ℂ} (hγ : Continuous γ) (hγU : ∀ x ∈ Ioo a b, γ x ∈ U)
    (hγinj : InjOn γ (Ioo a b))
    {b₀ : ℝ → ℂ} (hb₀ : Continuous b₀)
    (hb₀F : ∀ x ∈ Ioo a b, b₀ x = 0 → deriv F (γ x) = 0)
    {β : ℝ → ℝ → ℝ × ℝ → ℂ} (hβ : ∀ ε t, ContDiff ℝ 1 (β ε t))
    (hbound : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
      ‖β ε t p‖ ≤ C ∧
        ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤ C)
    (hbdry : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖β ε t (x, 0) - cexp (I * ε * t * ((w x - ht x : ℝ) : ℂ)) * b₀ x‖ ≤ δ) :
    ∀ x ∈ Icc a b, deriv w x = starDh x := by
  have hd := dense_deriv_ne_zero_comp hU hF hnc hγ hγU hγinj
  have hgood : Ioo a b ⊆ closure {x ∈ Ioo a b | b₀ x ≠ 0} := by
    refine hd.trans (closure_mono fun x hx => ⟨hx.1, fun h => hx.2 (hb₀F x hx.1 h)⟩)
  exact holomorphicTrace_boundary_claim_chart hab hη hμ hμim hw hht hstar hb₀ hgood hβ
    hbound hbdry

end PLaplaceGenus

#print axioms PLaplaceGenus.boundary_phase_deriv_eq_zero
#print axioms PLaplaceGenus.dense_deriv_ne_zero_comp
#print axioms PLaplaceGenus.holomorphicTrace_boundary_claim_chart
#print axioms PLaplaceGenus.holomorphicTrace_boundary_claim_chart_of_analytic
