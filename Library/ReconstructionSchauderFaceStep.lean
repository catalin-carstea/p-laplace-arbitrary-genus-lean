import ReconstructionSchauderFaceLocal

/-!
# Reconstruction, G1 face premise: one absorption step

Let `q₀` be a face centre and let the data `RSZeroData` hold on the half ball `K_r = K(q₀, r)`.
Write `rsHB g H S` for "`H` is a Hölder constant of the gradient `g` on `S`". If `H` is a Hölder
constant on `K_t`, then for every scale `ρ ≤ ρ₀` with `2ρ ≤ t - s`,

`H / 2 + A M ρ⁻¹ ρ^{-β}`

is a Hölder constant on `K_s` (`rs_absorb_step`), with `A`, `ρ₀` depending only on
`β, λ, Λ`. For a pair `x, y ∈ K_s`:

* if `|x - y| > ρ/16`, by the sup bound of `g` at the scale `η ρ` (interpolation,
  `rs_sup_small`), with `η` so small that the `H`-term is at most `H/4`;
* if `|x - y| ≤ ρ/16` and `x` is within `ρ/4` of the face, by the local face estimate
  `rs_local_face` on the half ball of radius `ρ` at the projection of `x`; the sup bound of `g` on
  that half ball is again interpolation, and `ρ ≤ ρ₀` makes the `H`-term at most `H/4`;
* otherwise by the local interior estimate `rs_local_interior` on the ball of radius `ρ/8`
  at `x`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- `H` is a Hölder constant of `g` on `S` (real-valued form). -/
def rsHB (β : ℝ≥0) (g : ChartPlane → Covector) (H : ℝ) (S : Set ChartPlane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ H * dist x y ^ (β : ℝ)

theorem rsHB.holder {β : ℝ≥0} {g : ChartPlane → Covector} {H : ℝ} {S : Set ChartPlane}
    (h : rsHB β g H S) (hH : 0 ≤ H) : HolderOnWith H.toNNReal β g S :=
  HolderOnWith.of_dist_le fun x hx y hy => by rw [Real.coe_toNNReal _ hH]; exact h x hx y hy

theorem rsHB.mono {β : ℝ≥0} {g : ChartPlane → Covector} {H H' : ℝ} {S S' : Set ChartPlane}
    (h : rsHB β g H S) (hS : S' ⊆ S) (hH : H ≤ H') : rsHB β g H' S' := fun x hx y hy =>
  (h x (hS hx) y (hS hy)).trans (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg dist_nonneg _))

theorem rs_patch_subset {z q : ChartPlane} {σ t : ℝ} (h : dist z q + σ ≤ t) :
    rrClosedPatch z σ ⊆ rrClosedPatch q t ∧ rrPatch z σ ⊆ rrPatch q t := by
  refine ⟨fun x hx => ⟨?_, hx.2⟩, fun x hx => ⟨?_, hx.2⟩⟩
  · have h1 : dist x z ≤ σ := hx.1
    rw [mem_closedBall]; linarith [dist_triangle x z q]
  · have h1 : dist x z < σ := hx.1
    rw [mem_ball]; linarith [dist_triangle x z q]

/-- The sup bound of the gradient at a small scale, by interpolation. -/
theorem rs_sup_small {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) {lam Lam r : ℝ} {q₀ : ChartPlane}
    {a : ChartPlane → Covector →L[ℝ] Covector} {f g : ChartPlane → Covector}
    {w : ChartPlane → ℝ} {M Kg : ℝ≥0} (d : RSZeroData β lam Lam r q₀ a f g w M Kg)
    {z : ChartPlane} {σ H : ℝ} (hz : 0 ≤ z 0) (hσ : 0 < σ) (hzr : dist z q₀ + σ < r)
    (hH0 : 0 ≤ H) (hH : rsHB β g H (rrClosedPatch z σ)) {x : ChartPlane}
    (hx : x ∈ rrClosedPatch z σ) :
    ‖g x‖ ≤ 2 * M / σ + 8 * ‖rbLin‖ * H * σ ^ (β : ℝ) := by
  have dz := d.restrict hzr
  have h := rs_norm_gradient_le_of_holder hz hσ hβ dz.wcont dz.wdiff (hH.holder hH0) dz.wbd hx
  rw [Real.coe_toNNReal _ hH0] at h
  have h2 : (2 * σ) ^ (β : ℝ) ≤ 2 * σ ^ (β : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hσ.le]
    have : (2 : ℝ) ^ (β : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hβ1.le)
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hσ.le _)
  have hc : 0 ≤ ‖rbLin‖ * H := by positivity
  calc ‖g x‖ ≤ (2 * M + 2 * (‖rbLin‖ * H * (2 * σ) ^ (β : ℝ) * (2 * σ))) / σ := h
    _ = 2 * M / σ + 4 * (‖rbLin‖ * H) * (2 * σ) ^ (β : ℝ) := by field_simp; ring
    _ ≤ 2 * M / σ + 4 * (‖rbLin‖ * H) * (2 * σ ^ (β : ℝ)) := by gcongr
    _ = 2 * M / σ + 8 * ‖rbLin‖ * H * σ ^ (β : ℝ) := by ring


/-- `b^β ≤ b` for `b ≥ 1`, `β ≤ 1`. -/
theorem rs_rpow_le_self {b : ℝ} (hb : 1 ≤ b) {β : ℝ≥0} (hβ1 : β < 1) : b ^ (β : ℝ) ≤ b := by
  conv_rhs => rw [← Real.rpow_one b]
  exact Real.rpow_le_rpow_of_exponent_le hb (by exact_mod_cast hβ1.le)

/-- A small number with a prescribed `β`-th power. -/
theorem rs_exists_rpow_eq {β : ℝ≥0} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ^ (β : ℝ) = δ := by
  have hβ0 : (β : ℝ) ≠ 0 := by exact_mod_cast hβ.ne'
  refine ⟨δ ^ (β : ℝ)⁻¹, Real.rpow_pos_of_pos hδ _, Real.rpow_le_one hδ.le hδ1 (by positivity),
    Real.rpow_inv_rpow hδ.le hβ0⟩

set_option maxHeartbeats 1000000 in
/-- **One absorption step.** -/
theorem rs_absorb_step (hCC : ReconstructionFlatDivergenceSchauderConstFacePremise)
    (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1) (lam Lam : ℝ) (hlam : 0 < lam) :
    ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ (r : ℝ) (q₀ : ChartPlane)
      (a : ChartPlane → Covector →L[ℝ] Covector) (f g : ChartPlane → Covector)
      (w : ChartPlane → ℝ) (M Kg : ℝ≥0), q₀ 0 = 0 → RSZeroData β lam Lam r q₀ a f g w M Kg →
      ∀ s t ρ H : ℝ, 0 ≤ s → 0 < ρ → ρ ≤ ρ₀ → 2 * ρ ≤ t - s → t ≤ r → 0 ≤ H →
      rsHB β g H (rrClosedPatch q₀ t) →
      rsHB β g (H / 2 + A * M * ρ⁻¹ * ρ ^ (-(β : ℝ))) (rrClosedPatch q₀ s) := by
  obtain ⟨θ, CF, hθ, hθ2, hCF0, hF⟩ := rs_local_face hCC β hβ hβ1 lam Lam hlam
  set k : ℝ := 8 / θ
  have hk : 16 ≤ k := by
    simp only [k]; rw [le_div_iff₀ hθ]; linarith
  have hk0 : 0 < k := by linarith
  have hkθ : ∀ ρ : ℝ, ρ * θ = 8 * ρ / k := fun ρ => by simp only [k]; field_simp
  obtain ⟨CI, hCI0, hI⟩ := rs_local_interior β hβ hβ1 lam Lam hlam
  set c₀ : ℝ := ‖rbLin‖
  have hc₀ : 0 ≤ c₀ := by positivity
  set L : ℝ := (Lam.toNNReal : ℝ)
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  set δ₁ : ℝ := (4 * (CF + 1) * (8 * c₀ + 1) * (L + 1))⁻¹
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith)) (by linarith)) (by linarith))
  set δ₂ : ℝ := (128 * k * (c₀ + 1))⁻¹
  have hδ₂ : 0 < δ₂ := by positivity
  have hδ₂1 : δ₂ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  obtain ⟨ρ₀, hρ₀, hρ₀1, hρ₀β⟩ := rs_exists_rpow_eq hβ hδ₁ hδ₁1
  obtain ⟨η, hη, hη1, hηβ⟩ := rs_exists_rpow_eq hβ hδ₂ hδ₂1
  refine ⟨CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η, ρ₀, by positivity, hρ₀, hρ₀1, ?_⟩
  intro r q₀ a f g w M Kg hq0 d s t ρ H hs hρ hρρ₀ hst htr hH0 hH x hx y hy
  have hρ1 : ρ ≤ 1 := hρρ₀.trans hρ₀1
  have hρβ : ρ ^ (β : ℝ) ≤ δ₁ := hρ₀β ▸ Real.rpow_le_rpow hρ.le hρρ₀ β.coe_nonneg
  have hρβ0 : 0 ≤ ρ ^ (β : ℝ) := Real.rpow_nonneg hρ.le _
  have hρmβ : 1 ≤ ρ ^ (-(β : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by simp)
  have hxs : dist x q₀ ≤ s := hx.1
  have hys : dist y q₀ ≤ s := hy.1
  have hx0 : 0 ≤ x 0 := hx.2
  have hy0 : 0 ≤ y 0 := hy.2
  have hdβ : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
  set Q : ℝ := M * ρ⁻¹ * ρ ^ (-(β : ℝ))
  have hQ0 : 0 ≤ Q := by positivity
  have hMQ : (M : ℝ) * ρ⁻¹ ≤ Q := le_mul_of_one_le_right (by positivity) hρmβ
  have hgoal : (CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η) * M * ρ⁻¹ * ρ ^ (-(β : ℝ)) =
      (CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η) * Q := by simp only [Q]; ring
  rw [hgoal]
  have hA1 : 0 ≤ CF * (1 + 2 * L) := by positivity
  have hA2 : 0 ≤ CI * k ^ 2 := by positivity
  have hA3 : 0 ≤ 8 * k / η := by positivity
  suffices hsuff : dist (g x) (g y) ≤ (H / 4 + (CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η) * Q) *
      dist x y ^ (β : ℝ) by
    refine hsuff.trans (mul_le_mul_of_nonneg_right ?_ hdβ)
    linarith
  rcases le_or_gt (dist x y) (ρ / (2 * k)) with hn | hf
  · have hn' : dist x y ≤ ρ / 32 := hn.trans (div_le_div_of_nonneg_left hρ.le (by norm_num)
      (by linarith))
    rcases le_or_gt (x 0) (2 * ρ / k) with hA | hB
    · -- Near the face: the local face estimate at the projection of `x`.
      set p := rsFaceProj x
      have hp0 : p 0 = 0 := rsFaceProj_zero x
      have hxp : dist x p = x 0 := by rw [dist_rsFaceProj, abs_of_nonneg hx0]
      have hA' : x 0 ≤ ρ / 4 := hA.trans (by rw [div_le_div_iff₀ hk0 (by norm_num)]; nlinarith)
      have hpq : dist p q₀ ≤ s + ρ / 4 := by
        have := dist_triangle p x q₀
        rw [dist_comm p x] at this
        linarith
      have hpt : dist p q₀ + ρ ≤ t := by linarith
      have hpr : dist p q₀ + ρ < r := by linarith
      have dp := d.restrict hpr
      have hHp : rsHB β g H (rrClosedPatch p ρ) := hH.mono (rs_patch_subset hpt).1 le_rfl
      have hGp : ∀ z ∈ rrClosedPatch p ρ,
          ‖g z‖ ≤ ((2 * M / ρ + 8 * c₀ * H * ρ ^ (β : ℝ) : ℝ).toNNReal : ℝ) := fun z hz => by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact rs_sup_small hβ hβ1 d hp0.ge hρ hpr hH0 hHp hz
      have hxK : x ∈ rrClosedPatch p (ρ * θ) := by
        refine ⟨?_, hx0⟩
        rw [mem_closedBall, hkθ, hxp]
        refine hA.trans (div_le_div_of_nonneg_right (by linarith) hk0.le)
      have hyK : y ∈ rrClosedPatch p (ρ * θ) := by
        refine ⟨?_, hy0⟩
        have := dist_triangle y x p
        rw [dist_comm y x] at this
        rw [mem_closedBall, hkθ]
        have h1 : ρ / (2 * k) + 2 * ρ / k ≤ 8 * ρ / k := by
          rw [div_add_div _ _ (by positivity) hk0.ne', div_le_div_iff₀ (by positivity) hk0]
          nlinarith
        linarith
      have h := hF p ρ a f g w M Kg _ H.toNNReal hρ hρ1 hp0 dp hGp (hHp.holder hH0) x hxK y hyK
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hH0] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hdβ)
      have e1 : L * (2 * M / ρ) ≤ 2 * L * Q := by
        have : (2 : ℝ) * M / ρ = 2 * (M * ρ⁻¹) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hMQ (by positivity : (0:ℝ) ≤ 2 * L)
        linarith
      have e2 : CF * L * (8 * c₀ + 1) * ρ ^ (β : ℝ) ≤ 1 / 4 := by
        have h1 : CF * L * (8 * c₀ + 1) ≤ (CF + 1) * (8 * c₀ + 1) * (L + 1) := by
          have e : (CF + 1) * (8 * c₀ + 1) * (L + 1) = CF * L * (8 * c₀ + 1) +
              CF * (8 * c₀ + 1) + (8 * c₀ + 1) * L + (8 * c₀ + 1) := by ring
          have : 0 ≤ CF * (8 * c₀ + 1) := by positivity
          have : 0 ≤ (8 * c₀ + 1) * L := by positivity
          linarith
        have h2 : (CF + 1) * (8 * c₀ + 1) * (L + 1) * δ₁ = 1 / 4 := by
          simp only [δ₁]; field_simp
        calc CF * L * (8 * c₀ + 1) * ρ ^ (β : ℝ)
            ≤ (CF + 1) * (8 * c₀ + 1) * (L + 1) * δ₁ :=
              mul_le_mul h1 hρβ hρβ0 (by positivity)
          _ = 1 / 4 := h2
      have e3 : CF * (L * ρ ^ (β : ℝ) * H + L * (8 * c₀ * H * ρ ^ (β : ℝ))) ≤ H / 4 := by
        have : CF * (L * ρ ^ (β : ℝ) * H + L * (8 * c₀ * H * ρ ^ (β : ℝ))) =
            (CF * L * (8 * c₀ + 1) * ρ ^ (β : ℝ)) * H := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right e2 hH0
        linarith
      have e4 : CF * (L * (2 * M / ρ)) ≤ CF * (2 * L * Q) := mul_le_mul_of_nonneg_left e1 hCF0
      calc CF * (M * ρ⁻¹ * ρ ^ (-(β : ℝ)) + L * (2 * M / ρ + 8 * c₀ * H * ρ ^ (β : ℝ)) +
            L * ρ ^ (β : ℝ) * H)
          = CF * Q + CF * (L * (2 * M / ρ)) +
              CF * (L * ρ ^ (β : ℝ) * H + L * (8 * c₀ * H * ρ ^ (β : ℝ))) := by
            simp only [Q]; ring
        _ ≤ CF * Q + CF * (2 * L * Q) + H / 4 := by linarith
        _ ≤ H / 4 + (CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η) * Q := by
            have e : (CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η) * Q =
                CF * Q + CF * (2 * L * Q) + CI * k ^ 2 * Q + 8 * k / η * Q := by ring
            have := mul_nonneg hA2 hQ0
            have := mul_nonneg hA3 hQ0
            linarith
    · -- Away from the face: the local interior estimate on the ball of radius `ρ/k` at `x`.
      have hρk : ρ / k ≤ ρ / 16 := div_le_div_of_nonneg_left hρ.le (by norm_num) hk
      have hρk0 : 0 < ρ / k := by positivity
      have hxr : dist x q₀ + ρ / k < r := by linarith
      have dx := d.restrict hxr
      have hxK : x ∈ rrClosedPatch x (ρ / k / 2) := ⟨mem_closedBall_self (by positivity), hx0⟩
      have hyK : y ∈ rrClosedPatch x (ρ / k / 2) := by
        refine ⟨?_, hy0⟩
        rw [mem_closedBall, dist_comm]
        have : ρ / (2 * k) = ρ / k / 2 := by field_simp
        linarith
      have hxk : ρ / k < x 0 := by
        have : ρ / k < 2 * ρ / k := div_lt_div_of_pos_right (by linarith) hk0
        linarith
      have h := hI x (ρ / k) a f g w M Kg hρk0 (by linarith) hxk dx x hxK y hyK
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hdβ)
      have h8 : (ρ / k) ^ (-(β : ℝ)) ≤ k * ρ ^ (-(β : ℝ)) := by
        rw [Real.div_rpow hρ.le hk0.le, Real.rpow_neg hk0.le, div_inv_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (rs_rpow_le_self (by linarith) hβ1)
          (Real.rpow_nonneg hρ.le _)
      have h8' : (M : ℝ) * (ρ / k)⁻¹ * (ρ / k) ^ (-(β : ℝ)) ≤ k ^ 2 * Q := by
        have : (M : ℝ) * (ρ / k)⁻¹ = k * (M * ρ⁻¹) := by field_simp
        rw [this]
        have : 0 ≤ (M : ℝ) * ρ⁻¹ := by positivity
        calc k * (M * ρ⁻¹) * (ρ / k) ^ (-(β : ℝ)) ≤ k * (M * ρ⁻¹) * (k * ρ ^ (-(β : ℝ))) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = k ^ 2 * Q := by simp only [Q]; ring
      have h9 := mul_le_mul_of_nonneg_left h8' hCI0
      have e : (CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η) * Q =
          CF * (1 + 2 * L) * Q + CI * (k ^ 2 * Q) + 8 * k / η * Q := by ring
      have : 0 ≤ CF * (1 + 2 * L) * Q := by positivity
      have : 0 ≤ 8 * k / η * Q := by positivity
      linarith
  · -- Far pairs: the sup bound at scale `η ρ`.
    set σ := η * ρ
    have hσ : 0 < σ := by positivity
    have hσρ : σ ≤ ρ := mul_le_of_le_one_left hρ.le hη1
    have hsup : ∀ z, dist z q₀ ≤ s → 0 ≤ z 0 →
        ‖g z‖ ≤ 2 * M / σ + 8 * c₀ * H * σ ^ (β : ℝ) := fun z hz hz0 => by
      have hzt : dist z q₀ + σ ≤ t := by linarith
      have hzr : dist z q₀ + σ < r := by linarith
      exact rs_sup_small hβ hβ1 d hz0 hσ hzr hH0 (hH.mono (rs_patch_subset hzt).1 le_rfl)
        ⟨mem_closedBall_self hσ.le, hz0⟩
    set S : ℝ := 2 * (2 * M / σ + 8 * c₀ * H * σ ^ (β : ℝ))
    have hS : dist (g x) (g y) ≤ S := by
      rw [dist_eq_norm]
      have := hsup x hxs hx0
      have := hsup y hys hy0
      linarith [norm_sub_le (g x) (g y)]
    have hσβ : σ ^ (β : ℝ) = δ₂ * ρ ^ (β : ℝ) := by
      simp only [σ]; rw [Real.mul_rpow hη.le hρ.le, hηβ]
    have hS0 : 0 ≤ S := by positivity
    have h16 : (ρ / (2 * k)) ^ (β : ℝ) * ((2 * k) ^ (β : ℝ) * ρ ^ (-(β : ℝ))) = 1 := by
      rw [Real.div_rpow hρ.le (by positivity), Real.rpow_neg hρ.le]
      have : (0 : ℝ) < (2 * k) ^ (β : ℝ) := by positivity
      have : (0 : ℝ) < ρ ^ (β : ℝ) := Real.rpow_pos_of_pos hρ _
      field_simp
    have hdf : (ρ / (2 * k)) ^ (β : ℝ) ≤ dist x y ^ (β : ℝ) :=
      Real.rpow_le_rpow (by positivity) hf.le β.coe_nonneg
    have hW : 0 ≤ (2 * k) ^ (β : ℝ) * ρ ^ (-(β : ℝ)) := by positivity
    have hS1 : S ≤ S * ((2 * k) ^ (β : ℝ) * ρ ^ (-(β : ℝ))) * dist x y ^ (β : ℝ) := by
      calc S = S * ((ρ / (2 * k)) ^ (β : ℝ) * ((2 * k) ^ (β : ℝ) * ρ ^ (-(β : ℝ)))) := by
            rw [h16, mul_one]
        _ ≤ S * (dist x y ^ (β : ℝ) * ((2 * k) ^ (β : ℝ) * ρ ^ (-(β : ℝ)))) := by gcongr
        _ = _ := by ring
    refine hS.trans (hS1.trans (mul_le_mul_of_nonneg_right ?_ hdβ))
    have h16le : (2 * k) ^ (β : ℝ) ≤ 2 * k := rs_rpow_le_self (by linarith) hβ1
    have hρρ : ρ ^ (β : ℝ) * ρ ^ (-(β : ℝ)) = 1 := by
      rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
    have e : S * ((2 * k) ^ (β : ℝ) * ρ ^ (-(β : ℝ))) =
        (4 * (2 * k) ^ (β : ℝ) / η) * Q +
          16 * (2 * k) ^ (β : ℝ) * c₀ * δ₂ * H * (ρ ^ (β : ℝ) * ρ ^ (-(β : ℝ))) := by
      simp only [S, Q, σ]
      rw [hσβ]
      field_simp
      ring
    rw [e, hρρ, mul_one]
    have e1 : 4 * (2 * k) ^ (β : ℝ) / η * Q ≤ 8 * k / η * Q := by
      apply mul_le_mul_of_nonneg_right _ hQ0
      apply div_le_div_of_nonneg_right _ hη.le
      linarith
    have e2 : 16 * (2 * k) ^ (β : ℝ) * c₀ * δ₂ * H ≤ H / 4 := by
      have h1 : c₀ * δ₂ ≤ 1 / (128 * k) := by
        simp only [δ₂]
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : 16 * (2 * k) ^ (β : ℝ) * (c₀ * δ₂) ≤ 16 * (2 * k) * (1 / (128 * k)) :=
        mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      have h3 : 16 * (2 * k) * (1 / (128 * k)) = 1 / 4 := by field_simp; ring
      have : 16 * (2 * k) ^ (β : ℝ) * c₀ * δ₂ * H = (16 * (2 * k) ^ (β : ℝ) * (c₀ * δ₂)) * H :=
        by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right h2 hH0
      rw [h3] at this
      linarith
    have e : (CF * (1 + 2 * L) + CI * k ^ 2 + 8 * k / η) * Q =
        CF * (1 + 2 * L) * Q + CI * k ^ 2 * Q + 8 * k / η * Q := by ring
    have : 0 ≤ CF * (1 + 2 * L) * Q := by positivity
    have : 0 ≤ CI * k ^ 2 * Q := by positivity
    linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_sup_small
#print axioms PLaplaceGenus.rs_absorb_step
