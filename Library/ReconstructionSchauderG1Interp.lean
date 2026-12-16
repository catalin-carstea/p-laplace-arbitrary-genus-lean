import ReconstructionSchauderG1Cover
import ReconstructionBootstrapLimit

/-!
# Reconstruction, G1: the sup bound by interpolation

On a closed patch `K = K(q₀, ρ)` a function `w` with `|w| ≤ M`, continuous on `K` and
differentiable on the open patch with an `H`-Hölder gradient `g`, satisfies
`‖g‖ ≤ (2 M + 2 c H (2ρ)^{1+β}) / ρ` on `K` (`rs_norm_gradient_le_of_holder`): Taylor's bound
from `x ∈ K` to the two points `p ± (ρ/2) eᵢ` of the inscribed ball at `p = q₀ + (ρ/2) e₀`.

Hence the core premise follows from its **seminorm form**
`ReconstructionFlatDivergenceSchauderSeminormPremise`, which only asks for the Hölder seminorm
bound on the half-size patch (`reconstructionFlatDivergenceSchauderCorePremise_of_seminorm`).
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- **G1 core premise, seminorm form**: the Hölder seminorm estimate of the gradient on the
half-size patch, at face centres and interior balls, with zero face data. -/
def ReconstructionFlatDivergenceSchauderSeminormPremise : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (lam Lam r : ℝ), 0 < lam → 0 < r → ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
    (q₀ 0 = 0 ∨ r < q₀ 0) → RSZeroData β lam Lam r q₀ a f g w M Kg →
    HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ (r / 2))

/-- Taylor's bound within the closed patch. -/
theorem rs_taylor_closed {q₀ : ChartPlane} {ρ : ℝ} (hq₀ : 0 ≤ q₀ 0) (hρ : 0 < ρ)
    {w : ChartPlane → ℝ} {g : ChartPlane → Covector} {H β : ℝ≥0} (hβ : 0 < β)
    (hw : ContinuousOn w (rrClosedPatch q₀ ρ))
    (hdw : ∀ q ∈ rrPatch q₀ ρ, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q)
    (hg : HolderOnWith H β g (rrClosedPatch q₀ ρ))
    {x y : ChartPlane} (hx : x ∈ rrClosedPatch q₀ ρ) (hy : y ∈ rrClosedPatch q₀ ρ) :
    ‖w y - w x - rbLin (g x) (y - x)‖ ≤ ‖rbLin‖ * H * ‖y - x‖ ^ (β : ℝ) * ‖y - x‖ := by
  have hder := rb_hasFDerivWithinAt_of_chartDifferential hq₀ hρ hw hdw (hg.continuousOn hβ)
  have hseg : segment ℝ x y ⊆ rrClosedPatch q₀ ρ :=
    (rb_convex_rrClosedPatch q₀ ρ).segment_subset hx hy
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fun z => rbLin (g z))
    (fun z hz => (hder z (hseg hz)).mono hseg) (fun z hz => ?_) (convex_segment x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hzx : dist z x ≤ ‖y - x‖ := by
    have := segment_subset_closedBall_left x y hz
    rw [mem_closedBall, dist_comm x y, dist_eq_norm] at this
    exact this
  rw [← map_sub]
  calc ‖rbLin (g z - g x)‖ ≤ ‖rbLin‖ * ‖g z - g x‖ := rbLin.le_opNorm _
    _ ≤ ‖rbLin‖ * (H * dist z x ^ (β : ℝ)) := by
        gcongr
        rw [← dist_eq_norm]
        exact hg.dist_le (hseg hz) hx
    _ ≤ ‖rbLin‖ * (H * ‖y - x‖ ^ (β : ℝ)) := by gcongr
    _ = ‖rbLin‖ * H * ‖y - x‖ ^ (β : ℝ) := by ring

/-- **Interpolation**: the sup of the gradient from the sup of the function and the Hölder
seminorm of the gradient. -/
theorem rs_norm_gradient_le_of_holder {q₀ : ChartPlane} {ρ : ℝ} (hq₀ : 0 ≤ q₀ 0) (hρ : 0 < ρ)
    {w : ChartPlane → ℝ} {g : ChartPlane → Covector} {H β M : ℝ≥0} (hβ : 0 < β)
    (hw : ContinuousOn w (rrClosedPatch q₀ ρ))
    (hdw : ∀ q ∈ rrPatch q₀ ρ, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q)
    (hg : HolderOnWith H β g (rrClosedPatch q₀ ρ))
    (hM : ∀ q ∈ rrClosedPatch q₀ ρ, |w q| ≤ M)
    {x : ChartPlane} (hx : x ∈ rrClosedPatch q₀ ρ) :
    ‖g x‖ ≤ (2 * M + 2 * (‖rbLin‖ * H * (2 * ρ) ^ (β : ℝ) * (2 * ρ))) / ρ := by
  set p : ChartPlane := q₀ + (ρ / 2) • EuclideanSpace.single 0 1
  have hp0 : p 0 = q₀ 0 + ρ / 2 := by simp [p]
  have hpq : dist p q₀ = ρ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  set T : ℝ := ‖rbLin‖ * H * (2 * ρ) ^ (β : ℝ) * (2 * ρ)
  have hT : 0 ≤ T := by positivity
  -- Points of the inscribed ball lie in the patch.
  have hmem : ∀ y, dist y p ≤ ρ / 2 → y ∈ rrClosedPatch q₀ ρ := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall]; linarith [dist_triangle y p q₀]
    · show 0 ≤ y 0
      have h1 : |y 0 - p 0| ≤ dist y p := by
        have := PiLp.norm_apply_le (p := 2) (y - p) 0
        rw [dist_eq_norm]
        simpa using this
      have := (abs_le.1 h1).1
      linarith
  have hdist : ∀ y ∈ rrClosedPatch q₀ ρ, ‖y - x‖ ≤ 2 * ρ := by
    intro y hy
    rw [← dist_eq_norm]
    calc dist y x ≤ dist y q₀ + dist q₀ x := dist_triangle _ _ _
      _ ≤ ρ + ρ := add_le_add hy.1 (by rw [dist_comm]; exact hx.1)
      _ = 2 * ρ := by ring
  have hE : ∀ y ∈ rrClosedPatch q₀ ρ, ‖w y - w x - rbLin (g x) (y - x)‖ ≤ T := by
    intro y hy
    refine (rs_taylor_closed hq₀ hρ hβ hw hdw hg hx hy).trans ?_
    have hd := hdist y hy
    have hd0 : 0 ≤ ‖y - x‖ := norm_nonneg _
    have h1 : ‖y - x‖ ^ (β : ℝ) ≤ (2 * ρ) ^ (β : ℝ) := Real.rpow_le_rpow hd0 hd β.coe_nonneg
    have hc : 0 ≤ ‖rbLin‖ * (H : ℝ) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) hd hd0 (by positivity)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  set y₁ : ChartPlane := p + (ρ / 2) • EuclideanSpace.single i 1
  set y₂ : ChartPlane := p - (ρ / 2) • EuclideanSpace.single i 1
  have hs : ‖(ρ / 2) • EuclideanSpace.single i (1 : ℝ)‖ = ρ / 2 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hy₁ : y₁ ∈ rrClosedPatch q₀ ρ := hmem y₁ (by
    rw [dist_eq_norm, add_sub_cancel_left, hs])
  have hy₂ : y₂ ∈ rrClosedPatch q₀ ρ := hmem y₂ (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hs])
  have h₁ := hE y₁ hy₁
  have h₂ := hE y₂ hy₂
  have hlin : rbLin (g x) (y₁ - x) - rbLin (g x) (y₂ - x) = ρ * g x i := by
    rw [← map_sub]
    have : y₁ - x - (y₂ - x) = ρ • e i := by
      simp only [y₁, y₂, EuclideanSpace.basisFun_apply]
      module
    rw [this, map_smul, rbLin_apply_basis, smul_eq_mul]
  have hkey : ρ * g x i = (w y₁ - w y₂) - (w y₁ - w x - rbLin (g x) (y₁ - x)) +
      (w y₂ - w x - rbLin (g x) (y₂ - x)) := by rw [← hlin]; ring
  have hb : |ρ * g x i| ≤ 2 * M + 2 * T := by
    rw [hkey]
    have hw1 := hM y₁ hy₁
    have hw2 := hM y₂ hy₂
    rw [Real.norm_eq_abs] at h₁ h₂
    calc |(w y₁ - w y₂) - (w y₁ - w x - rbLin (g x) (y₁ - x)) +
          (w y₂ - w x - rbLin (g x) (y₂ - x))|
        ≤ |w y₁ - w y₂| + |w y₁ - w x - rbLin (g x) (y₁ - x)| +
          |w y₂ - w x - rbLin (g x) (y₂ - x)| := by
          refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (|w y₁| + |w y₂|) + T + T := by
          gcongr
          exact abs_sub _ _
      _ ≤ (M + M) + T + T := by gcongr
      _ = 2 * M + 2 * T := by ring
  rw [Real.norm_eq_abs, le_div_iff₀ hρ, mul_comm]
  rwa [abs_mul, abs_of_pos hρ] at hb

/-- **The core premise from its seminorm form.** -/
theorem reconstructionFlatDivergenceSchauderCorePremise_of_seminorm
    (h : ReconstructionFlatDivergenceSchauderSeminormPremise) :
    ReconstructionFlatDivergenceSchauderCorePremise := by
  intro β hβ hβ1 lam Lam r hlam hr
  obtain ⟨C₁, hC₁⟩ := h β hβ hβ1 lam Lam r hlam hr
  set C₂ : ℝ := max C₁ 0
  set ρ : ℝ := r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set B : ℝ := (2 + 2 * (‖rbLin‖ * C₂ * (2 * ρ) ^ (β : ℝ) * (2 * ρ))) / ρ
  refine ⟨max C₂ B, ?_⟩
  intro q₀ a f g w M Kg hc d
  have hq₀ : 0 ≤ q₀ 0 := by rcases hc with h0 | h0 <;> [exact h0.ge; linarith]
  have hH := hC₁ q₀ a f g w M Kg hc d
  have hH' : HolderOnWith (C₂ * M).toNNReal β g (rrClosedPatch q₀ ρ) :=
    hH.mono_const (Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) M.coe_nonneg))
  have hsub : rrClosedPatch q₀ ρ ⊆ rrClosedPatch q₀ r := rrClosedPatch_mono q₀ (by linarith)
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hdw : ∀ q ∈ rrPatch q₀ ρ, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q :=
    fun q hq => d.wdiff q (rrPatch_mono q₀ (by linarith) hq)
  refine ⟨fun x hx => ?_, hH'.mono_const (Real.toNNReal_le_toNNReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) M.coe_nonneg))⟩
  have hb := rs_norm_gradient_le_of_holder hq₀ hρ hβ (d.wcont.mono hsub) hdw hH'
    (fun q hq => d.wbd q (hsub hq)) hx
  refine hb.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_right C₂ B)
    M.coe_nonneg))
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [B]
  field_simp

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_taylor_closed
#print axioms PLaplaceGenus.rs_norm_gradient_le_of_holder
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderCorePremise_of_seminorm
