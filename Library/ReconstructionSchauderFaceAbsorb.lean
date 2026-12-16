import ReconstructionSchauderFaceStep

/-!
# Reconstruction, G1 face premise: absorption

The face premise `ReconstructionFlatDivergenceSchauderFacePremise` follows from its
constant-coefficient case on the unit half ball,
`ReconstructionFlatDivergenceSchauderConstFacePremise`
(`reconstructionFlatDivergenceSchauderFacePremise_of_const`).

The a-priori Hölder constant `Kg` of the gradient on `K_r = K(q₀, r)` is finite. With the radii
`t_j = r - (r/2) (3/4)^j` (so `t_0 = r/2`, `t_j ↑ r`) and the scales
`ρ_j = κ (t_{j+1} - t_j)`, one absorption step (`rs_absorb_step`) passes from a Hölder constant
`H` on `K_{t_{j+1}}` to `H/2 + A M ρ_j⁻¹ ρ_j^{-β}` on `K_{t_j}`. Since
`ρ_j⁻¹ ρ_j^{-β} = D q^j` with `q = (4/3)^{1+β} ≤ 16/9`, induction gives the Hölder constant
`2^{-n} Kg + 9 A M D` on `K_{r/2}` for every `n` (`rs_absorb_iterate`), and `n → ∞` gives
`9 A D M`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- `(c τ^j)⁻¹ (c τ^j)^{-β} = c⁻¹ c^{-β} (τ⁻¹ τ^{-β})^j`. -/
theorem rs_scale_pow {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (β : ℝ) (j : ℕ) :
    (c * τ ^ j)⁻¹ * (c * τ ^ j) ^ (-β) = c⁻¹ * c ^ (-β) * (τ⁻¹ * τ ^ (-β)) ^ j := by
  rw [Real.mul_rpow hc.le (pow_nonneg hτ.le _), ← Real.rpow_natCast_mul hτ.le, mul_comm (j : ℝ),
    Real.rpow_mul_natCast hτ.le, mul_inv, ← inv_pow, mul_pow]
  ring

/-- **The iteration.** -/
theorem rs_absorb_iterate {β : ℝ≥0} {lam Lam r : ℝ} (hr : 0 < r) {q₀ : ChartPlane}
    {a : ChartPlane → Covector →L[ℝ] Covector} {f g : ChartPlane → Covector}
    {w : ChartPlane → ℝ} {M Kg : ℝ≥0} (d : RSZeroData β lam Lam r q₀ a f g w M Kg)
    {A ρ₀ κ q D : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) (hκr : κ * r ≤ ρ₀)
    (hq : q ≤ 16 / 9) (hq0 : 0 ≤ q) (hD : 0 ≤ D)
    (hρ : ∀ j : ℕ, (κ * ((r / 8) * (3 / 4 : ℝ) ^ j))⁻¹ *
      (κ * ((r / 8) * (3 / 4 : ℝ) ^ j)) ^ (-(β : ℝ)) = D * q ^ j)
    (hstep : ∀ s t ρ H : ℝ, 0 ≤ s → 0 < ρ → ρ ≤ ρ₀ → 2 * ρ ≤ t - s → t ≤ r → 0 ≤ H →
      rsHB β g H (rrClosedPatch q₀ t) →
      rsHB β g (H / 2 + A * M * ρ⁻¹ * ρ ^ (-(β : ℝ))) (rrClosedPatch q₀ s)) :
    ∀ n j : ℕ, rsHB β g ((1 / 2 : ℝ) ^ n * Kg + 9 * A * M * D * q ^ j)
      (rrClosedPatch q₀ (r - (r / 2) * (3 / 4 : ℝ) ^ j)) := by
  have hτ : ∀ j : ℕ, (0 : ℝ) < (3 / 4 : ℝ) ^ j := fun j => by positivity
  have hτ1 : ∀ j : ℕ, (3 / 4 : ℝ) ^ j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hX0 : ∀ j : ℕ, 0 ≤ 9 * A * M * D * q ^ j := fun j => by positivity
  intro n
  induction n with
  | zero =>
    intro j
    have hsub : rrClosedPatch q₀ (r - (r / 2) * (3 / 4 : ℝ) ^ j) ⊆ rrClosedPatch q₀ r :=
      rrClosedPatch_mono q₀ (by have := hτ j; nlinarith)
    have h0 : rsHB β g Kg (rrClosedPatch q₀ r) := fun x hx y hy => d.ghol.dist_le hx hy
    refine h0.mono hsub ?_
    have := hX0 j
    simp only [pow_zero, one_mul]
    linarith
  | succ n ih =>
    intro j
    set X : ℝ := (1 / 2 : ℝ) ^ n * Kg + 9 * A * M * D * q ^ (j + 1)
    set ρ : ℝ := κ * ((r / 8) * (3 / 4 : ℝ) ^ j)
    have hρ0 : 0 < ρ := by have := hτ j; positivity
    have hρ₀' : ρ ≤ ρ₀ := by
      have h1 : (r / 8) * (3 / 4 : ℝ) ^ j ≤ r := by have := hτ1 j; nlinarith
      calc ρ ≤ κ * r := mul_le_mul_of_nonneg_left h1 hκ.le
        _ ≤ ρ₀ := hκr
    have hgap : (r - (r / 2) * (3 / 4 : ℝ) ^ (j + 1)) - (r - (r / 2) * (3 / 4 : ℝ) ^ j) =
        (r / 8) * (3 / 4 : ℝ) ^ j := by rw [pow_succ]; ring
    have h2ρ : 2 * ρ ≤ (r - (r / 2) * (3 / 4 : ℝ) ^ (j + 1)) - (r - (r / 2) * (3 / 4 : ℝ) ^ j) := by
      rw [hgap]
      have : 0 ≤ (r / 8) * (3 / 4 : ℝ) ^ j := by have := hτ j; positivity
      simp only [ρ]
      nlinarith
    have hs0 : 0 ≤ r - (r / 2) * (3 / 4 : ℝ) ^ j := by have := hτ1 j; nlinarith
    have htr : r - (r / 2) * (3 / 4 : ℝ) ^ (j + 1) ≤ r := by have := hτ (j + 1); nlinarith
    have hX : 0 ≤ X := by positivity
    have h := hstep _ _ ρ X hs0 hρ0 hρ₀' h2ρ htr hX (ih (j + 1))
    refine h.mono subset_rfl ?_
    have e : A * M * ρ⁻¹ * ρ ^ (-(β : ℝ)) = A * M * D * q ^ j := by
      rw [mul_assoc (A * M), hρ j]; ring
    rw [e]
    have hqj : 0 ≤ A * M * D * q ^ j := by positivity
    have h1 : X / 2 = (1 / 2 : ℝ) ^ (n + 1) * Kg + 9 / 2 * q * (A * M * D * q ^ j) := by
      simp only [X]; ring
    have h2 : 9 / 2 * q * (A * M * D * q ^ j) ≤ 8 * (A * M * D * q ^ j) :=
      mul_le_mul_of_nonneg_right (by linarith) hqj
    rw [h1]
    have h3 : 9 * A * M * D * q ^ j = 9 * (A * M * D * q ^ j) := by ring
    rw [h3]
    linarith

/-- **The face premise from its constant-coefficient case.** -/
theorem reconstructionFlatDivergenceSchauderFacePremise_of_const
    (hCC : ReconstructionFlatDivergenceSchauderConstFacePremise) :
    ReconstructionFlatDivergenceSchauderFacePremise := by
  intro β hβ hβ1 lam Lam r hlam hr
  obtain ⟨A, ρ₀, hA, hρ₀, -, hstep⟩ := rs_absorb_step hCC β hβ hβ1 lam Lam hlam
  set κ : ℝ := min (1 / 2) (ρ₀ / r)
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ2 : κ ≤ 1 / 2 := min_le_left _ _
  have hκr : κ * r ≤ ρ₀ := by
    calc κ * r ≤ ρ₀ / r * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = ρ₀ := div_mul_cancel₀ _ hr.ne'
  set c : ℝ := κ * (r / 8)
  have hc : 0 < c := by positivity
  set q : ℝ := (3 / 4 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ (-(β : ℝ))
  set D : ℝ := c⁻¹ * c ^ (-(β : ℝ))
  have hD : 0 ≤ D := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 16 / 9 := by
    have h1 : (3 / 4 : ℝ) ^ (-(β : ℝ)) = (4 / 3 : ℝ) ^ (β : ℝ) := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      norm_num
    have h2 : (4 / 3 : ℝ) ^ (β : ℝ) ≤ 4 / 3 := rs_rpow_le_self (by norm_num) hβ1
    simp only [q]
    rw [h1]
    norm_num
    linarith
  have hρ : ∀ j : ℕ, (κ * ((r / 8) * (3 / 4 : ℝ) ^ j))⁻¹ *
      (κ * ((r / 8) * (3 / 4 : ℝ) ^ j)) ^ (-(β : ℝ)) = D * q ^ j := fun j => by
    rw [← mul_assoc]
    exact rs_scale_pow hc (by norm_num) _ j
  refine ⟨9 * A * D, ?_⟩
  intro q₀ a f g w M Kg hq₀ d
  have hit := rs_absorb_iterate hr d hA hκ hκ2 hκr hq hq0 hD hρ
    (hstep r q₀ a f g w M Kg hq₀ d)
  have hr2 : r - (r / 2) * (3 / 4 : ℝ) ^ 0 = r / 2 := by ring
  have hCM : 0 ≤ 9 * A * D * M := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ hCM]
  have hdβ : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hn : ∀ n : ℕ, dist (g x) (g y) ≤
      ((1 / 2 : ℝ) ^ n * Kg + 9 * A * M * D) * dist x y ^ (β : ℝ) := fun n => by
    have h := hit n 0
    rw [hr2, pow_zero, mul_one] at h
    exact h x hx y hy
  have ht : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n * Kg + 9 * A * M * D) * dist x y ^ (β : ℝ))
      atTop (𝓝 ((0 * Kg + 9 * A * M * D) * dist x y ^ (β : ℝ))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).add_const
      _).mul_const _
  have := ge_of_tendsto' ht hn
  refine this.trans (le_of_eq ?_)
  ring

/-- **G1 from the constant-coefficient face premise.** -/
theorem reconstructionFlatDivergenceSchauderPremise_of_const
    (hCC : ReconstructionFlatDivergenceSchauderConstFacePremise) :
    ReconstructionFlatDivergenceSchauderPremise :=
  reconstructionFlatDivergenceSchauderPremise_of_face
    (reconstructionFlatDivergenceSchauderFacePremise_of_const hCC)

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_scale_pow
#print axioms PLaplaceGenus.rs_absorb_iterate
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderFacePremise_of_const
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderPremise_of_const
