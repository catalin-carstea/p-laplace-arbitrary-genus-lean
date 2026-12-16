import ReconstructionSchauderFaceReflect

/-!
# Reconstruction, G1 face premise: the reflected solution

For zero face data on the unit patch at a face centre `q₀` and the oblique reflection
`S = rsRefl m`, we define the odd reflections

* `rsExtW m w x = w x` for `x₀ ≥ 0`, `-w (S x)` otherwise,
* `rsExtG m g x = g x` for `x₀ ≥ 0`, `-Sᵀ g (S x)` otherwise,
* `rsExtF m f x = f x` for `x₀ ≥ 0`, `-S f (S x)` otherwise,

and prove on the full ball `B(q₀, ρ)`, `(2 + 4|m|) ρ ≤ 1`:

* `g₁ = 0` on the face (`rs_g_one_face`), so `rsExtG` is Hölder across the face;
* with the trace condition `f₁ = m f₀`, `rsExtF` is Hölder across the face;
* `rsExtW` is differentiable at every point of the open ball with differential `rsExtG`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

open TauCeti

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The odd reflection of `w`. -/
def rsExtW (m : ℝ) (w : ChartPlane → ℝ) (x : ChartPlane) : ℝ :=
  if 0 ≤ x 0 then w x else -w (rsRefl m x)

/-- The reflected gradient. -/
def rsExtG (m : ℝ) (g : ChartPlane → Covector) (x : ChartPlane) : Covector :=
  if 0 ≤ x 0 then g x else -rsSt m (g (rsRefl m x))

/-- The reflected field. -/
def rsExtF (m : ℝ) (f : ChartPlane → Covector) (x : ChartPlane) : Covector :=
  if 0 ≤ x 0 then f x else -rsSv m (f (rsRefl m x))

variable {β : ℝ≥0} {lam Lam : ℝ} {q₀ : ChartPlane} {A : Covector →L[ℝ] Covector}
  {f g : ChartPlane → Covector} {w : ChartPlane → ℝ} {M Kg : ℝ≥0} {m ρ : ℝ}

/-! ### Geometry of the ball -/

theorem rs_dist_rsRefl_center (hq₀ : q₀ 0 = 0) (x : ChartPlane) :
    dist (rsRefl m x) q₀ ≤ (2 + 4 * |m|) * dist x q₀ := by
  conv_lhs => rw [← rsRefl_face (m := m) hq₀]
  exact rs_dist_rsRefl_le m x q₀

theorem rs_rho_lt_one (hρ : 0 < ρ) (hμ : (2 + 4 * |m|) * ρ ≤ 1) : ρ < 1 := by
  nlinarith [abs_nonneg m]

theorem rs_upper_mem (hρ : 0 < ρ) (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane}
    (hx : x ∈ closedBall q₀ ρ) (hx0 : 0 ≤ x 0) : x ∈ rrClosedPatch q₀ 1 :=
  ⟨closedBall_subset_closedBall (rs_rho_lt_one hρ hμ).le hx, hx0⟩

theorem rs_upper_mem_patch (hρ : 0 < ρ) (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane}
    (hx : x ∈ ball q₀ ρ) (hx0 : 0 < x 0) : x ∈ rrPatch q₀ 1 :=
  ⟨ball_subset_ball (rs_rho_lt_one hρ hμ).le hx, hx0⟩

theorem rs_lower_mem (hq₀ : q₀ 0 = 0) (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane}
    (hx : x ∈ closedBall q₀ ρ) (hx0 : x 0 ≤ 0) : rsRefl m x ∈ rrClosedPatch q₀ 1 := by
  refine ⟨?_, by simp [rsRefl_apply_zero, hx0]⟩
  rw [mem_closedBall] at hx ⊢
  refine (rs_dist_rsRefl_center hq₀ x).trans ?_
  have : (2 + 4 * |m|) * dist x q₀ ≤ (2 + 4 * |m|) * ρ :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  linarith

theorem rs_lower_mem_patch (hq₀ : q₀ 0 = 0) (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane}
    (hx : x ∈ ball q₀ ρ) (hx0 : x 0 < 0) : rsRefl m x ∈ rrPatch q₀ 1 := by
  refine ⟨?_, by simp [rsRefl_apply_zero, hx0]⟩
  rw [mem_ball] at hx ⊢
  refine (rs_dist_rsRefl_center hq₀ x).trans_lt ?_
  have : (2 + 4 * |m|) * dist x q₀ < (2 + 4 * |m|) * ρ :=
    mul_lt_mul_of_pos_left hx (by positivity)
  linarith

/-! ### The tangential derivative vanishes on the face -/

theorem rs_g_one_face {a : ChartPlane → Covector →L[ℝ] Covector} (hβ : 0 < β)
    (hq₀ : q₀ 0 = 0) (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) {x : ChartPlane}
    (hx : x ∈ rrClosedPatch q₀ 1) (hx0 : x 0 = 0) (hxd : dist x q₀ < 1) : g x 1 = 0 := by
  set C : ℝ := ‖rbLin‖ * Kg
  have key : ∀ t : ℝ, 0 < t → t < 1 - dist x q₀ → |g x 1| ≤ C * t ^ (β : ℝ) := by
    intro t ht htd
    set y : ChartPlane := x + t • e 1
    have hyx : y - x = t • e 1 := by simp [y]
    have hny : ‖y - x‖ = t := by
      rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      simp
    have hy0 : y 0 = 0 := by simp [y, hx0]
    have hy : y ∈ rrClosedPatch q₀ 1 := by
      refine ⟨?_, hy0.symm.le⟩
      rw [mem_closedBall]
      calc dist y q₀ ≤ dist y x + dist x q₀ := dist_triangle _ _ _
        _ = t + dist x q₀ := by rw [dist_eq_norm, hny]
        _ ≤ 1 := by linarith
    have ht' := rs_taylor_closed hq₀.symm.le one_pos hβ d.wcont d.wdiff d.ghol hx hy
    have hn1 : ‖t • e 1‖ = t := by rw [← hyx, hny]
    rw [d.face y hy hy0, d.face x hx hx0, hyx, hn1, map_smul, rbLin_apply_basis] at ht'
    simp only [zero_sub, smul_eq_mul, Real.norm_eq_abs] at ht'
    rw [neg_zero, zero_sub, abs_neg, abs_mul, abs_of_pos ht] at ht'
    have : t * |g x 1| ≤ t * (C * t ^ (β : ℝ)) := by
      calc t * |g x 1| ≤ ‖rbLin‖ * Kg * t ^ (β : ℝ) * t := ht'
        _ = t * (C * t ^ (β : ℝ)) := by ring
    exact le_of_mul_le_mul_left this ht
  by_contra hne
  have hpos : 0 < |g x 1| := abs_pos.2 hne
  have hc : Tendsto (fun t : ℝ => C * t ^ (β : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => C * t ^ (β : ℝ) :=
      continuous_const.mul (Real.continuous_rpow_const β.coe_nonneg)
    have h0 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow (NNReal.coe_ne_zero.2 hβ.ne')] using h0
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ (β : ℝ) < |g x 1| := hc.eventually (gt_mem_nhds hpos)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 - dist x q₀ :=
    nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and h3)).exists
  exact absurd (key t ht3 ht2) (not_le.2 ht1)

/-! ### Lower formulas -/

theorem rsExtG_lower {a : ChartPlane → Covector →L[ℝ] Covector} (hβ : 0 < β)
    (hq₀ : q₀ 0 = 0) (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane} (hx : x ∈ closedBall q₀ ρ) (hx0 : x 0 ≤ 0) :
    rsExtG m g x = -rsSt m (g (rsRefl m x)) := by
  unfold rsExtG
  split_ifs with h
  · have h0 : x 0 = 0 := le_antisymm hx0 h
    rw [rsRefl_face h0, rs_neg_rsSt_of_one]
    exact rs_g_one_face hβ hq₀ d (rs_upper_mem hρ hμ hx h) h0
      ((mem_closedBall.1 hx).trans_lt (rs_rho_lt_one hρ hμ))
  · rfl

theorem rsExtF_lower (hρ : 0 < ρ) (hμ : (2 + 4 * |m|) * ρ ≤ 1)
    (htr : ∀ q ∈ rrClosedPatch q₀ 1, q 0 = 0 → f q 1 = m * f q 0) {x : ChartPlane}
    (hx : x ∈ closedBall q₀ ρ) (hx0 : x 0 ≤ 0) :
    rsExtF m f x = -rsSv m (f (rsRefl m x)) := by
  unfold rsExtF
  split_ifs with h
  · have h0 : x 0 = 0 := le_antisymm hx0 h
    rw [rsRefl_face h0, rs_neg_rsSv_of_trace (htr x (rs_upper_mem hρ hμ hx h) h0)]
  · rfl

theorem rsExtW_lower {a : ChartPlane → Covector →L[ℝ] Covector}
    (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane} (hx : x ∈ closedBall q₀ ρ) (hx0 : x 0 ≤ 0) :
    rsExtW m w x = -w (rsRefl m x) := by
  unfold rsExtW
  split_ifs with h
  · have h0 : x 0 = 0 := le_antisymm hx0 h
    rw [rsRefl_face h0, d.face x (rs_upper_mem hρ hμ hx h) h0, neg_zero]
  · rfl

/-! ### Hölder bounds -/

theorem rs_rpow_mul_le {μ d : ℝ} (hμ : 1 ≤ μ) (hd : 0 ≤ d) (hβ1 : β < 1) :
    (μ * d) ^ (β : ℝ) ≤ μ * d ^ (β : ℝ) := by
  rw [Real.mul_rpow (by linarith) hd]
  exact mul_le_mul_of_nonneg_right (rs_rpow_le_self hμ hβ1) (Real.rpow_nonneg hd _)

theorem rs_lower_holder (hq₀ : q₀ 0 = 0) (hβ1 : β < 1) (hμ : (2 + 4 * |m|) * ρ ≤ 1)
    {u : ChartPlane → Covector} {K : ℝ≥0} (hu : HolderOnWith K β u (rrClosedPatch q₀ 1))
    {T : Covector → Covector} (hT : ∀ a b, dist (T a) (T b) ≤ (1 + 2 * |m|) * dist a b)
    {x y : ChartPlane} (hx : x ∈ closedBall q₀ ρ) (hy : y ∈ closedBall q₀ ρ) (hx0 : x 0 ≤ 0)
    (hy0 : y 0 ≤ 0) :
    dist (T (u (rsRefl m x))) (T (u (rsRefl m y))) ≤
      (1 + 2 * |m|) * K * (2 + 4 * |m|) * dist x y ^ (β : ℝ) := by
  have hm := abs_nonneg m
  have h1 := hu.dist_le (rs_lower_mem hq₀ hμ hx hx0) (rs_lower_mem hq₀ hμ hy hy0)
  have h2 : dist (rsRefl m x) (rsRefl m y) ^ (β : ℝ) ≤ (2 + 4 * |m|) * dist x y ^ (β : ℝ) :=
    (Real.rpow_le_rpow dist_nonneg (rs_dist_rsRefl_le m x y) β.coe_nonneg).trans
      (rs_rpow_mul_le (by linarith) dist_nonneg hβ1)
  calc _ ≤ (1 + 2 * |m|) * dist (u (rsRefl m x)) (u (rsRefl m y)) := hT _ _
    _ ≤ (1 + 2 * |m|) * (K * ((2 + 4 * |m|) * dist x y ^ (β : ℝ))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    _ = _ := by ring

theorem rsExtG_holder {a : ChartPlane → Covector →L[ℝ] Covector} (hβ : 0 < β) (hβ1 : β < 1)
    (hq₀ : q₀ 0 = 0) (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) :
    ∀ x ∈ closedBall q₀ ρ, ∀ y ∈ closedBall q₀ ρ, dist (rsExtG m g x) (rsExtG m g y) ≤
      (Kg + (1 + 2 * |m|) * Kg * (2 + 4 * |m|)) * dist x y ^ (β : ℝ) := by
  have hm := abs_nonneg m
  refine rs_glue_holder (convex_closedBall q₀ ρ) β.coe_nonneg Kg.coe_nonneg (by positivity)
    (fun x hx y hy hx0 hy0 => ?_) (fun x hx y hy hx0 hy0 => ?_)
  · simp only [rsExtG, hx0, hy0, ↓reduceIte]
    exact d.ghol.dist_le (rs_upper_mem hρ hμ hx hx0) (rs_upper_mem hρ hμ hy hy0)
  · rw [rsExtG_lower hβ hq₀ d hρ hμ hx hx0, rsExtG_lower hβ hq₀ d hρ hμ hy hy0]
    exact rs_lower_holder hq₀ hβ1 hμ d.ghol (rs_dist_neg_rsSt_le m) hx hy hx0 hy0

theorem rsExtF_holder {a : ChartPlane → Covector →L[ℝ] Covector} (hβ1 : β < 1)
    (hq₀ : q₀ 0 = 0) (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1)
    (htr : ∀ q ∈ rrClosedPatch q₀ 1, q 0 = 0 → f q 1 = m * f q 0) :
    ∀ x ∈ closedBall q₀ ρ, ∀ y ∈ closedBall q₀ ρ, dist (rsExtF m f x) (rsExtF m f y) ≤
      (M + (1 + 2 * |m|) * M * (2 + 4 * |m|)) * dist x y ^ (β : ℝ) := by
  have hm := abs_nonneg m
  refine rs_glue_holder (convex_closedBall q₀ ρ) β.coe_nonneg M.coe_nonneg (by positivity)
    (fun x hx y hy hx0 hy0 => ?_) (fun x hx y hy hx0 hy0 => ?_)
  · simp only [rsExtF, hx0, hy0, ↓reduceIte]
    exact d.fhol.dist_le (rs_upper_mem hρ hμ hx hx0) (rs_upper_mem hρ hμ hy hy0)
  · rw [rsExtF_lower hρ hμ htr hx hx0, rsExtF_lower hρ hμ htr hy hy0]
    exact rs_lower_holder hq₀ hβ1 hμ d.fhol (rs_dist_neg_rsSv_le m) hx hy hx0 hy0

theorem rsExtF_norm_le {a : ChartPlane → Covector →L[ℝ] Covector} (hq₀ : q₀ 0 = 0)
    (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane} (hx : x ∈ closedBall q₀ ρ) :
    ‖rsExtF m f x‖ ≤ (1 + 2 * |m|) * M := by
  have hm := abs_nonneg m
  unfold rsExtF
  split_ifs with h
  · have := d.fbd x (rs_upper_mem hρ hμ hx h)
    nlinarith [M.coe_nonneg]
  · rw [norm_neg]
    refine (rs_norm_rsSv_le m _).trans ?_
    exact mul_le_mul_of_nonneg_left (d.fbd _ (rs_lower_mem hq₀ hμ hx (not_le.1 h).le))
      (by positivity)

theorem rsExtW_abs_le {a : ChartPlane → Covector →L[ℝ] Covector} (hq₀ : q₀ 0 = 0)
    (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane} (hx : x ∈ closedBall q₀ ρ) :
    |rsExtW m w x| ≤ M := by
  unfold rsExtW
  split_ifs with h
  · exact d.wbd x (rs_upper_mem hρ hμ hx h)
  · rw [abs_neg]; exact d.wbd _ (rs_lower_mem hq₀ hμ hx (not_le.1 h).le)

theorem rsExtW_continuousOn {a : ChartPlane → Covector →L[ℝ] Covector} (hq₀ : q₀ 0 = 0)
    (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) : ContinuousOn (rsExtW m w) (closedBall q₀ ρ) := by
  have hcl1 : closure {x : ChartPlane | 0 ≤ x 0} ⊆ {x | 0 ≤ x 0} :=
    closure_minimal subset_rfl (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  have hcl2 : closure {x : ChartPlane | ¬ 0 ≤ x 0} ⊆ {x | x 0 ≤ 0} :=
    closure_minimal (fun x hx => (not_le.1 hx).le)
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  show ContinuousOn (fun x => if 0 ≤ x 0 then w x else -w (rsRefl m x)) _
  refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
  · rw [frontier_eq_closure_inter_closure] at hx
    have h1 := hcl1 hx.2.1
    have h2 : x 0 ≤ 0 := hcl2 (by have := hx.2.2; rwa [Set.compl_ofPred] at this)
    have h0 : x 0 = 0 := le_antisymm h2 h1
    rw [rsRefl_face h0, d.face x (rs_upper_mem hρ hμ hx.1 h1) h0, neg_zero]
  · exact d.wcont.mono fun x hx => rs_upper_mem hρ hμ hx.1 (hcl1 hx.2)
  · refine (d.wcont.comp (rsRefl m).continuous.continuousOn
      fun x (hx : x ∈ closedBall q₀ ρ ∩ closure {a : ChartPlane | ¬ 0 ≤ a 0}) =>
      rs_lower_mem hq₀ hμ hx.1 (hcl2 hx.2)).neg

/-! ### Differentiability -/

theorem rsExtW_hasFDerivAt {a : ChartPlane → Covector →L[ℝ] Covector} (hβ : 0 < β)
    (hβ1 : β < 1) (hq₀ : q₀ 0 = 0) (d : RSZeroData β lam Lam 1 q₀ a f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) {x : ChartPlane} (hx : x ∈ ball q₀ ρ) :
    HasFDerivAt (rsExtW m w) (rbLin (rsExtG m g x)) x := by
  have hm := abs_nonneg m
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
  · -- lower half
    have hSx := rs_lower_mem_patch hq₀ hμ hx hx0
    obtain ⟨hdw, hgw⟩ := d.wdiff _ hSx
    have hw : HasFDerivAt w (rbLin (g (rsRefl m x))) (rsRefl m x) := by
      rw [← hgw, ← rb_fderiv_eq_rbLin]; exact hdw.hasFDerivAt
    have hc := (hw.comp x (rsRefl m).hasFDerivAt).neg
    rw [rbLin_comp_rsRefl, ← map_neg] at hc
    have hG : rsExtG m g x = -rsSt m (g (rsRefl m x)) := by
      simp [rsExtG, not_le.2 hx0]
    rw [hG]
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds
      (show x ∈ {b : ChartPlane | b 0 < 0} from hx0)]
      with y hy
    simp [rsExtW, not_le.2 (show y 0 < 0 from hy)]
  · -- face point
    have hxK : x ∈ rrClosedPatch q₀ 1 := rs_upper_mem hρ hμ (ball_subset_closedBall hx) hx0.ge
    have hg1 : g x 1 = 0 := rs_g_one_face hβ hq₀ d hxK hx0
      ((mem_ball.1 hx).trans (rs_rho_lt_one hρ hμ))
    have hG : rsExtG m g x = g x := by simp [rsExtG, hx0]
    rw [hG]
    set μ : ℝ := 2 + 4 * |m|
    have hμ1 : 1 ≤ μ := by simp only [μ]; linarith
    refine rs_hasFDerivAt_of_taylor (C := ‖rbLin‖ * Kg * μ * μ) (β := β)
      (NNReal.coe_pos.2 hβ) ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy' : y ∈ closedBall q₀ ρ := ball_subset_closedBall hy
    have hwx : rsExtW m w x = 0 := by
      simp [rsExtW, hx0, d.face x hxK hx0]
    rw [hwx, sub_zero]
    have hR : 0 ≤ ‖rbLin‖ * (Kg : ℝ) := by positivity
    by_cases hy0 : 0 ≤ y 0
    · have hyK := rs_upper_mem hρ hμ hy' hy0
      have ht := rs_taylor_closed hq₀.symm.le one_pos hβ d.wcont d.wdiff d.ghol hxK hyK
      rw [d.face x hxK hx0, sub_zero] at ht
      have he : rsExtW m w y = w y := by simp [rsExtW, hy0]
      rw [he]
      refine ht.trans ?_
      have hn := norm_nonneg (y - x)
      have hp := Real.rpow_nonneg hn (β : ℝ)
      have h1 : ‖rbLin‖ * (Kg : ℝ) ≤ ‖rbLin‖ * Kg * μ * μ := by
        have : 1 ≤ μ * μ := by nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp) hn
    · have hy0' : y 0 ≤ 0 := (not_le.1 hy0).le
      have hSK := rs_lower_mem hq₀ hμ hy' hy0'
      have ht := rs_taylor_closed hq₀.symm.le one_pos hβ d.wcont d.wdiff d.ghol hxK hSK
      rw [d.face x hxK hx0, sub_zero] at ht
      have he : rsExtW m w y = -w (rsRefl m y) := by simp [rsExtW, hy0]
      have hSx : rsRefl m y - x = rsRefl m (y - x) := by
        rw [map_sub, rsRefl_face hx0]
      have hlin : rbLin (g x) (rsRefl m (y - x)) = -rbLin (g x) (y - x) := by
        rw [← ContinuousLinearMap.comp_apply, rbLin_comp_rsRefl, ← neg_neg (rsSt m (g x)),
          rs_neg_rsSt_of_one hg1, map_neg, neg_apply]
      rw [hSx, hlin] at ht
      rw [he]
      have hneg : -w (rsRefl m y) - rbLin (g x) (y - x) =
          -(w (rsRefl m y) - -rbLin (g x) (y - x)) := by ring
      rw [hneg, norm_neg]
      refine ht.trans ?_
      have hn := norm_nonneg (y - x)
      have hS := rs_norm_rsRefl_le m (y - x)
      have hSn := norm_nonneg (rsRefl m (y - x))
      have hp : ‖rsRefl m (y - x)‖ ^ (β : ℝ) ≤ μ * ‖y - x‖ ^ (β : ℝ) :=
        (Real.rpow_le_rpow hSn hS β.coe_nonneg).trans (rs_rpow_mul_le hμ1 hn hβ1)
      have hp0 := Real.rpow_nonneg hSn (β : ℝ)
      calc ‖rbLin‖ * Kg * ‖rsRefl m (y - x)‖ ^ (β : ℝ) * ‖rsRefl m (y - x)‖
          ≤ ‖rbLin‖ * Kg * (μ * ‖y - x‖ ^ (β : ℝ)) * (μ * ‖y - x‖) := by
            gcongr
        _ = ‖rbLin‖ * Kg * μ * μ * ‖y - x‖ ^ (β : ℝ) * ‖y - x‖ := by ring
  · -- upper half
    have hxP := rs_upper_mem_patch hρ hμ hx hx0
    obtain ⟨hdw, hgw⟩ := d.wdiff _ hxP
    have hw : HasFDerivAt w (rbLin (g x)) x := by
      rw [← hgw, ← rb_fderiv_eq_rbLin]; exact hdw.hasFDerivAt
    have hG : rsExtG m g x = g x := by simp [rsExtG, hx0.le]
    rw [hG]
    refine hw.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show x ∈ {b : ChartPlane | 0 < b 0} from hx0)]
      with y hy
    simp [rsExtW, (show 0 < y 0 from hy).le]

end PLaplaceGenus

#print axioms PLaplaceGenus.rsExtW_hasFDerivAt
#print axioms PLaplaceGenus.rsExtG_holder
#print axioms PLaplaceGenus.rsExtF_holder
#print axioms PLaplaceGenus.rsExtW_continuousOn
