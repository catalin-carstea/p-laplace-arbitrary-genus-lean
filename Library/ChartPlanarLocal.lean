import DegeneratePhaseSurfacePlanar

/-!
# Per-chart planar data: the critical-point bounds from local normal forms

`CritOrderLE φ z₀ D` : near `z₀`, `φ' = (u - z₀)^m g` with `g` analytic, `g z₀ ≠ 0` and
`m + 1 ≤ D` (the critical point of `φ` at `z₀`, if any, has order `m + 1 ≤ D`).

* `critOrderLE_eventually` : the condition propagates to a neighbourhood.
* `exists_crit_bounds` : if it holds on a compact `K`, there are a finite `P ⊆ K` and `c ≥ 0`
  with `φ' ≠ 0`, `|1/φ'| ≤ c ρ^{1-D}`, `|(1/φ')'| ≤ c ρ^{-D}` on `K \ P`, `ρ = distP P`.
-/

open Set Filter Function Complex Metric
open scoped Topology

noncomputable section

namespace PLaplaceGenus

namespace DegeneratePhase

/-- **Local normal form of a critical point of order `≤ D`.** -/
def CritOrderLE (φ : ℂ → ℂ) (z₀ : ℂ) (D : ℝ) : Prop :=
  ∃ m : ℕ, (m : ℝ) + 1 ≤ D ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
    deriv φ =ᶠ[𝓝 z₀] fun u => (u - z₀) ^ m * g u

/-- The local estimates in a ball around a normal-form point. -/
theorem local_crit_bound {ψ g : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} (hg : AnalyticAt ℂ g z₀)
    (hg0 : g z₀ ≠ 0) (hψ : ψ =ᶠ[𝓝 z₀] fun u => (u - z₀) ^ m * g u) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ γ > 0, ∃ B ≥ 0, ∀ z ∈ ball z₀ ε,
      (ψ =ᶠ[𝓝 z] fun u => (u - z₀) ^ m * g u) ∧ AnalyticAt ℂ g z ∧
      DifferentiableAt ℂ ψ z ∧ γ * ‖z - z₀‖ ^ m ≤ ‖ψ z‖ ∧
      ‖deriv ψ z‖ ≤ B * (m * ‖z - z₀‖ ^ (m - 1) + ‖z - z₀‖ ^ m) := by
  have hn : 0 < ‖g z₀‖ := norm_pos_iff.2 hg0
  have h1 : ∀ᶠ u in 𝓝 z₀, ‖g u - g z₀‖ < ‖g z₀‖ / 2 := by
    have := hg.continuousAt.tendsto
    exact (Metric.tendsto_nhds.1 this) _ (half_pos hn) |>.mono fun u hu => by
      rwa [dist_eq_norm] at hu
  have h2 : ∀ᶠ u in 𝓝 z₀, ‖deriv g u - deriv g z₀‖ < 1 := by
    have := hg.deriv.continuousAt.tendsto
    exact (Metric.tendsto_nhds.1 this) _ one_pos |>.mono fun u hu => by
      rwa [dist_eq_norm] at hu
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hψ.and hg.eventually_analyticAt).and h1).and h2)
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, ‖g z₀‖ / 2, half_pos hn,
    max (3 / 2 * ‖g z₀‖) (‖deriv g z₀‖ + 1), le_max_of_le_right (by positivity), ?_⟩
  intro z hz
  have hzε : z ∈ ball z₀ ε := ball_subset_ball (min_le_left _ _) hz
  have heq : ψ =ᶠ[𝓝 z] fun u => (u - z₀) ^ m * g u :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hzε) fun u hu => (hball u hu).1.1.1
  obtain ⟨⟨⟨-, hgz⟩, hgz1⟩, hgz2⟩ := hball z hzε
  have hd : HasDerivAt (fun u => (u - z₀) ^ m * g u)
      ((m : ℂ) * (z - z₀) ^ (m - 1) * 1 * g z + (z - z₀) ^ m * deriv g z) z :=
    (((hasDerivAt_id z).sub_const z₀).pow m).mul hgz.differentiableAt.hasDerivAt
  refine ⟨heq, hgz, hd.differentiableAt.congr_of_eventuallyEq heq, ?_, ?_⟩
  · rw [heq.eq_of_nhds, norm_mul, norm_pow, mul_comm (‖z - z₀‖ ^ m)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
    have := norm_sub_norm_le (g z₀) (g z₀ - g z)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  · rw [heq.deriv_eq, hd.deriv]
    have hgb : ‖g z‖ ≤ 3 / 2 * ‖g z₀‖ := by
      have := norm_le_insert' (g z) (g z₀)
      linarith [norm_sub_rev (g z) (g z₀)]
    have hdb : ‖deriv g z‖ ≤ ‖deriv g z₀‖ + 1 := by
      have := norm_le_insert' (deriv g z) (deriv g z₀)
      linarith [norm_sub_rev (deriv g z) (deriv g z₀)]
    set B := max (3 / 2 * ‖g z₀‖) (‖deriv g z₀‖ + 1)
    calc ‖(m : ℂ) * (z - z₀) ^ (m - 1) * 1 * g z + (z - z₀) ^ m * deriv g z‖
        ≤ m * ‖z - z₀‖ ^ (m - 1) * ‖g z‖ + ‖z - z₀‖ ^ m * ‖deriv g z‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp [norm_pow]
      _ ≤ m * ‖z - z₀‖ ^ (m - 1) * B + ‖z - z₀‖ ^ m * B := by
          gcongr
          · exact hgb.trans (le_max_left _ _)
          · exact hdb.trans (le_max_right _ _)
      _ = B * (m * ‖z - z₀‖ ^ (m - 1) + ‖z - z₀‖ ^ m) := by ring

/-- Pointwise conversion of the local estimates into the `distP` form. -/
theorem point_bound {a a' r d γ B D : ℝ} {m : ℕ} (hγ : 0 < γ) (hB : 0 ≤ B) (hd : 0 < d)
    (hd1 : d ≤ 1) (hmD : (m : ℝ) + 1 ≤ D)
    (hcase : m = 0 ∨ (d ≤ r ∧ r ≤ 1)) (ha : γ * r ^ m ≤ a)
    (ha' : a' ≤ B * (m * r ^ (m - 1) + r ^ m)) :
    0 < a ∧ a⁻¹ ≤ γ⁻¹ * d ^ (1 - D) ∧ a' / a ^ 2 ≤ B * (m + 1) / γ ^ 2 * d ^ (-D) := by
  rcases hcase with hm | ⟨hdr, hr1⟩
  · subst hm
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul, zero_add] at ha ha'
    have hapos : 0 < a := hγ.trans_le ha
    have e1 : 1 ≤ d ^ (1 - D) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
    have e2 : 1 ≤ d ^ (-D) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
    refine ⟨hapos, ?_, ?_⟩
    · calc a⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ ha
        _ ≤ γ⁻¹ * d ^ (1 - D) := le_mul_of_one_le_right (by positivity) e1
    · calc a' / a ^ 2 ≤ B / γ ^ 2 := by
            gcongr
      _ = B * (0 + 1) / γ ^ 2 := by ring
      _ ≤ B * (0 + 1) / γ ^ 2 * d ^ (-D) := le_mul_of_one_le_right (by positivity) e2
  · have hr : 0 < r := hd.trans_le hdr
    have hapos : 0 < a := (by positivity : 0 < γ * r ^ m).trans_le ha
    -- `r ^ k * d ^ (-D') ≥ 1` for `k ≤ D'`
    have key : ∀ (k : ℕ) (E : ℝ), (k : ℝ) ≤ E → 1 ≤ r ^ k * d ^ (-E) := by
      intro k E hk
      have h1 : r ^ (-E) ≤ d ^ (-E) := Real.rpow_le_rpow_of_nonpos hd hdr
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have h2 : r ^ (-(k : ℝ)) ≤ r ^ (-E) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
      have h3 : r ^ k * r ^ (-(k : ℝ)) = 1 := by
        rw [Real.rpow_neg hr.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
      calc (1 : ℝ) = r ^ k * r ^ (-(k : ℝ)) := h3.symm
        _ ≤ r ^ k * d ^ (-E) := by gcongr; exact h2.trans h1
    refine ⟨hapos, ?_, ?_⟩
    · have hk := key m (D - 1) (by linarith)
      rw [neg_sub] at hk
      calc a⁻¹ ≤ (γ * r ^ m)⁻¹ := inv_anti₀ (by positivity) ha
        _ = γ⁻¹ * (r ^ m)⁻¹ := by rw [mul_inv]
        _ ≤ γ⁻¹ * d ^ (1 - D) := by
          gcongr
          rw [inv_le_iff_one_le_mul₀' (by positivity)]
          linarith
    · have hk := key (m + 1) D (by push_cast; linarith)
      have hm1 : m * r ^ (m - 1) + r ^ m ≤ (m + 1) * r ^ (m - 1) := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm; simp
        · have : r ^ m ≤ r ^ (m - 1) := pow_le_pow_of_le_one hr.le hr1 (Nat.sub_le m 1)
          linarith
      have hrm : r ^ (m - 1) * r ^ (m + 1) ≤ (r ^ m) ^ 2 := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm; simp only [zero_tsub, pow_zero, zero_add, pow_one, one_mul, one_pow]
          exact hr1
        · rw [← pow_add, ← pow_mul]
          exact le_of_eq (by congr 1; omega)
      have hrpos : 0 < r ^ (m + 1) := by positivity
      calc a' / a ^ 2 ≤ B * ((m + 1) * r ^ (m - 1)) / (γ * r ^ m) ^ 2 := by
            gcongr
            exact ha'.trans (mul_le_mul_of_nonneg_left hm1 hB)
        _ ≤ B * ((m + 1) * r ^ (m - 1)) / (γ ^ 2 * (r ^ (m - 1) * r ^ (m + 1))) := by
            rw [mul_pow]
            gcongr
        _ = B * (m + 1) / γ ^ 2 * (r ^ (m + 1))⁻¹ := by
            have : 0 < r ^ (m - 1) := by positivity
            field_simp
        _ ≤ B * (m + 1) / γ ^ 2 * d ^ (-D) := by
            gcongr
            rw [inv_le_iff_one_le_mul₀' hrpos]
            linarith

/-- The normal-form condition propagates to a neighbourhood. -/
theorem critOrderLE_eventually {φ : ℂ → ℂ} {z₀ : ℂ} {D : ℝ} (hD : 1 ≤ D)
    (h : CritOrderLE φ z₀ D) : ∀ᶠ z in 𝓝 z₀, CritOrderLE φ z D := by
  obtain ⟨m, hm, g, hg, hg0, hψ⟩ := h
  obtain ⟨ε, hε, -, γ, hγ, B, -, hb⟩ := local_crit_bound hg hg0 hψ
  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun z hz => ?_
  obtain ⟨heq, hgz, -, hlow, -⟩ := hb z hz
  by_cases hzz : z = z₀
  · subst hzz; exact ⟨m, hm, g, hg, hg0, hψ⟩
  refine ⟨0, by simpa using hD, fun u => (u - z₀) ^ m * g u, ?_, ?_, ?_⟩
  · exact ((analyticAt_id.sub analyticAt_const).pow m).mul hgz
  · have : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hzz)
    have h2 : 0 < ‖(z - z₀) ^ m * g z‖ := by
      rw [← heq.eq_of_nhds]; exact (by positivity : 0 < γ * ‖z - z₀‖ ^ m).trans_le hlow
    exact norm_pos_iff.1 h2
  · simpa using heq

/-- **The critical-point bounds on a compact set** from local normal forms of order `≤ D`. -/
theorem exists_crit_bounds {φ : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) {D : ℝ}
    (hloc : ∀ z ∈ K, CritOrderLE φ z D) :
    ∃ (P : Finset ℂ) (c : ℝ), 0 ≤ c ∧ ∀ z ∈ K, z ∉ P → deriv φ z ≠ 0 ∧
      ‖(deriv φ z)⁻¹‖ ≤ c * distP P z ^ (1 - D) ∧
      ‖deriv (fun u => (deriv φ u)⁻¹) z‖ ≤ c * distP P z ^ (-D) := by
  choose! m hm g hg hg0 hψ using hloc
  have hl := fun z (hz : z ∈ K) => local_crit_bound (hg z hz) (hg0 z hz) (hψ z hz)
  choose! ε hε hε1 γ hγ B hB hb using hl
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ε x))
    fun x hx => ball_mem_nhds x (hε x hx)
  let P : Finset ℂ := t.filter fun x => m x ≠ 0
  let G : ℂ → ℝ := fun x => (γ x)⁻¹ + B x * (m x + 1) / γ x ^ 2
  have hG : ∀ x ∈ t, 0 ≤ G x := fun x hx => by
    have := hγ x (htK x hx); have := hB x (htK x hx); positivity
  refine ⟨P, ∑ x ∈ t, G x, Finset.sum_nonneg hG, fun z hz hzP => ?_⟩
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcov hz)
  have hxK := htK x hxt
  have hGle : G x ≤ ∑ x ∈ t, G x := Finset.single_le_sum hG hxt
  obtain ⟨heq, hgz, hdiff, hlow, hup⟩ := hb x hxK z hzx
  have hdpos := distP_pos hzP
  have hcase : m x = 0 ∨ (distP P z ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ 1) := by
    by_cases hmx : m x = 0
    · exact Or.inl hmx
    · refine Or.inr ⟨distP_le (Finset.mem_filter.2 ⟨hxt, hmx⟩) z, ?_⟩
      have := mem_ball_iff_norm.1 hzx
      linarith [hε1 x hxK]
  obtain ⟨hpos, hinv, hder⟩ := point_bound (hγ x hxK) (hB x hxK) hdpos (distP_le_one P z)
    (hm x hxK) hcase hlow hup
  have hne : deriv φ z ≠ 0 := norm_pos_iff.1 hpos
  have hγ0 := hγ x hxK
  have hB0 := hB x hxK
  have e1 : 0 ≤ distP P z ^ (1 - D) := Real.rpow_nonneg hdpos.le _
  have e2 : 0 ≤ distP P z ^ (-D) := Real.rpow_nonneg hdpos.le _
  refine ⟨hne, ?_, ?_⟩
  · rw [norm_inv]
    refine hinv.trans (mul_le_mul_of_nonneg_right ?_ e1)
    refine le_trans ?_ hGle
    simp only [G]
    have : 0 ≤ B x * (m x + 1) / γ x ^ 2 := by positivity
    linarith
  · have hdi : HasDerivAt (fun u => (deriv φ u)⁻¹) (-(deriv (deriv φ) z) / deriv φ z ^ 2) z :=
      hdiff.hasDerivAt.inv hne
    rw [hdi.deriv, norm_div, norm_neg, norm_pow]
    refine hder.trans (mul_le_mul_of_nonneg_right ?_ e2)
    refine le_trans ?_ hGle
    simp only [G]
    have : 0 ≤ (γ x)⁻¹ := by positivity
    linarith

end DegeneratePhase

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.local_crit_bound
#print axioms PLaplaceGenus.DegeneratePhase.point_bound
#print axioms PLaplaceGenus.DegeneratePhase.critOrderLE_eventually
#print axioms PLaplaceGenus.DegeneratePhase.exists_crit_bounds
