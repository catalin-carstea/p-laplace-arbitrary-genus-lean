import ReconstructionDivHolderCover
import ReconstructionSchauderFaceReflectWeak

/-!
# The flat divergence `C^α` premise: odd reflection at a face centre

At a face centre `q₀` (`q₀ 0 = 0`) with zero face data, the odd reflection across the face,

* `ũ = rsExtW 0 w` (`w` above, `-w ∘ R` below, `R x = (-x₀, x₁)`),
* `g̃ = rsExtG 0 g`, `f̃ = rsExtF 0 f`, and
* `ã x = a x` above, `P ∘ a (R x) ∘ P` below (`P ξ = (-ξ₀, ξ₁)`, `rdhExtA`),

is a classical (`C¹`) weak solution of `∂ᵢ(ãⁱʲ ∂ⱼ ũ + f̃ⁱ) = 0` on the full ball `B(q₀, r)`.
The reflected coefficient is again `λ`-elliptic and bounded by `Λ`, but in general discontinuous
across the face, so only its measurability survives. This module proves:

* `rdh_g_one_face`: the tangential derivative `g₁` vanishes on the face, so `ũ` is `C¹` across it
  (`rdh_extW_hasFDerivAt`, `rdh_extG_continuousOn`);
* `rdh_ext_weak`: the reflected weak equation;
* `rdh_face_of_interior`: the face-centre case of the core premise from the **interior premise**
  `ReconstructionDivHolderInteriorPremise` for bounded measurable coefficients.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- **Interior `C^α` estimate for divergence-form equations with bounded measurable
coefficients in the plane** (De Giorgi–Nash, Gilbarg–Trudinger Theorem 8.24, with right side
`∂ᵢfⁱ`, `f ∈ L^∞`; in two dimensions also Morrey's theorem, provable by Widman's hole-filling).
For an ellipticity constant `λ > 0`, a bound `Λ` and a radius `ρ` there are `0 < α ≤ 1` and `C`
such that: if on the ball `B(x₀, ρ)` the coefficient `a` is `λ`-elliptic, bounded by `Λ` and
measurable, `f` is measurable and bounded by `M`, `w` is bounded by `M`, differentiable with
continuous gradient `g`, and `∫ ∇χ · (a g + f) = 0` for smooth `χ` supported in the ball, then
`w` is `α`-Hölder with constant `C M` on the closed half-size ball. -/
def ReconstructionDivHolderInteriorPremise : Prop :=
  ∀ (lam Lam ρ : ℝ), 0 < lam → 0 < ρ →
  ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ,
  ∀ (x₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M : ℝ≥0),
    (∀ q ∈ ball x₀ ρ, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ a q η ⬝ᵥ η) →
    (∀ q ∈ ball x₀ ρ, ‖a q‖ ≤ Lam) →
    AEStronglyMeasurable a (volume.restrict (ball x₀ ρ)) →
    AEStronglyMeasurable f (volume.restrict (ball x₀ ρ)) →
    (∀ q ∈ ball x₀ ρ, ‖f q‖ ≤ M) →
    (∀ q ∈ ball x₀ ρ, |w q| ≤ M) →
    (∀ q ∈ ball x₀ ρ, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q) →
    ContinuousOn g (ball x₀ ρ) →
    (∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ ball x₀ ρ →
      (∫ q, fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q))) = 0) →
    HolderOnWith (C * M).toNNReal α w (closedBall x₀ (ρ / 2))

/-! ### The reflections `R` and `P` -/

/-- The covector reflection `P ξ = (-ξ₀, ξ₁)`. -/
def rdhP : Covector →L[ℝ] Covector :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => ![-ξ 0, ξ 1]
      map_add' := fun ξ η => by
        funext i; fin_cases i <;> simp; ring
      map_smul' := fun c ξ => by
        funext i; fin_cases i <;> simp }

theorem rdhP_apply_zero (ξ : Covector) : rdhP ξ 0 = -ξ 0 := rfl

theorem rdhP_apply_one (ξ : Covector) : rdhP ξ 1 = ξ 1 := rfl

theorem rdhP_eq_rsSv (ξ : Covector) : rdhP ξ = rsSv 0 ξ := by
  funext i; fin_cases i <;> simp [rdhP_apply_zero, rdhP_apply_one, rsSv]

theorem rdhP_eq_rsSt (ξ : Covector) : rdhP ξ = rsSt 0 ξ := by
  funext i; fin_cases i <;> simp [rdhP_apply_zero, rdhP_apply_one, rsSt]

theorem rdhP_invol (ξ : Covector) : rdhP (rdhP ξ) = ξ := by
  funext i; fin_cases i <;> simp [rdhP_apply_zero, rdhP_apply_one]

theorem rdh_norm_rdhP (ξ : Covector) : ‖rdhP ξ‖ = ‖ξ‖ := by
  have h : ∀ η : Covector, ‖rdhP η‖ ≤ ‖η‖ := fun η => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg η)).2 fun i => ?_
    fin_cases i
    · simpa [rdhP_apply_zero] using norm_le_pi_norm η 0
    · simpa [rdhP_apply_one] using norm_le_pi_norm η 1
  refine le_antisymm (h ξ) ?_
  simpa [rdhP_invol] using h (rdhP ξ)

theorem rdh_opNorm_rdhP_le : ‖rdhP‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by rw [rdh_norm_rdhP, one_mul]

theorem rdh_dot_rdhP (u v : Covector) : rdhP u ⬝ᵥ v = u ⬝ᵥ rdhP v := by
  simp [dotProduct, Fin.sum_univ_two, rdhP_apply_zero, rdhP_apply_one]

theorem rdh_dist_rsRefl (x y : ChartPlane) : dist (rsRefl 0 x) (rsRefl 0 y) = dist x y := by
  rw [rs_dist_eq_two, rs_dist_eq_two]
  simp only [rsRefl_apply_zero, rsRefl_apply_one]
  congr 1
  ring

theorem rdh_dist_rsRefl_center {q₀ : ChartPlane} (hq₀ : q₀ 0 = 0) (x : ChartPlane) :
    dist (rsRefl 0 x) q₀ = dist x q₀ := by
  conv_lhs => rw [← rsRefl_face (m := 0) hq₀]
  exact rdh_dist_rsRefl x q₀

/-- The reflected coefficient. -/
def rdhExtA (a : ChartPlane → Covector →L[ℝ] Covector) (x : ChartPlane) :
    Covector →L[ℝ] Covector :=
  if 0 ≤ x 0 then a x else (rdhP.comp (a (rsRefl 0 x))).comp rdhP

variable {lam Lam r : ℝ} {δ : ℝ → ℝ} {q₀ : ChartPlane}
  {a : ChartPlane → Covector →L[ℝ] Covector} {f g : ChartPlane → Covector}
  {w : ChartPlane → ℝ} {M : ℝ≥0}

/-! ### Geometry of the ball -/

theorem rdh_upper_mem {x : ChartPlane} (hx : x ∈ ball q₀ r) (hx0 : 0 ≤ x 0) :
    x ∈ rrClosedPatch q₀ r :=
  ⟨ball_subset_closedBall hx, hx0⟩

theorem rdh_lower_mem (hq₀ : q₀ 0 = 0) {x : ChartPlane} (hx : x ∈ closedBall q₀ r)
    (hx0 : x 0 ≤ 0) : rsRefl 0 x ∈ rrClosedPatch q₀ r := by
  refine ⟨?_, by simp [rsRefl_apply_zero, hx0]⟩
  rw [mem_closedBall, rdh_dist_rsRefl_center hq₀]
  exact hx

theorem rdh_lower_mem_patch (hq₀ : q₀ 0 = 0) {x : ChartPlane} (hx : x ∈ ball q₀ r)
    (hx0 : x 0 < 0) : rsRefl 0 x ∈ rrPatch q₀ r := by
  refine ⟨?_, by simp [rsRefl_apply_zero, hx0]⟩
  rw [mem_ball, rdh_dist_rsRefl_center hq₀]
  exact hx

/-! ### The tangential derivative vanishes on the face -/

theorem rdh_g_one_face (hq₀ : q₀ 0 = 0) (hr : 0 < r) (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    {x : ChartPlane} (hx : x ∈ ball q₀ r) (hx0 : x 0 = 0) : g x 1 = 0 := by
  have hxK : x ∈ rrClosedPatch q₀ r := rdh_upper_mem hx hx0.ge
  have hder := rb_hasFDerivWithinAt_of_chartDifferential hq₀.ge hr d.wcont d.wdiff d.gcont x hxK
  set ε : ℝ := r - dist x q₀
  have hε : 0 < ε := by have := mem_ball.1 hx; simp only [ε]; linarith
  set ℓ : ℝ → ChartPlane := fun t => x + t • e 1
  have hℓ : HasDerivAt ℓ ((1 : ℝ) • e 1) 0 := ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add x
  have hmaps : MapsTo ℓ (Ioo (-ε) ε) (rrClosedPatch q₀ r) := by
    intro t ht
    refine ⟨?_, by simp [ℓ, hx0]⟩
    rw [mem_closedBall]
    calc dist (x + t • e 1) q₀ ≤ dist (x + t • e 1) x + dist x q₀ := dist_triangle _ _ _
      _ = |t| + dist x q₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; simp
      _ ≤ r := by
          have : |t| < ε := abs_lt.2 ⟨ht.1, ht.2⟩
          simp only [ε] at this; linarith
  have hℓ0 : ℓ 0 = x := by simp [ℓ]
  have hcomp := (hℓ0 ▸ hder).comp_hasDerivWithinAt (0 : ℝ) hℓ.hasDerivWithinAt hmaps
  have hIoo : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hat := hcomp.hasDerivAt hIoo
  have hzero : (w ∘ ℓ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hIoo] with t ht
    exact d.face _ (hmaps ht) (by simp [ℓ, hx0])
  have h0 := (hat.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [one_smul, rbLin_apply_basis] at h0
  simpa [ℓ] using h0

/-! ### The reflected solution is `C¹` -/

theorem rdh_extW_eq_lower (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    {x : ChartPlane} (hx : x ∈ closedBall q₀ r) (hx0 : x 0 ≤ 0) :
    rsExtW 0 w x = -w (rsRefl 0 x) := by
  unfold rsExtW
  split_ifs with h
  · have h0 : x 0 = 0 := le_antisymm hx0 h
    rw [rsRefl_face h0, d.face x ⟨hx, h⟩ h0, neg_zero]
  · rfl

theorem rdh_extW_hasFDerivAt (hq₀ : q₀ 0 = 0) (hr : 0 < r)
    (d : RDHZeroData lam Lam r δ q₀ a f g w M) {x : ChartPlane} (hx : x ∈ ball q₀ r) :
    HasFDerivAt (rsExtW 0 w) (rbLin (rsExtG 0 g x)) x := by
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
  · -- lower half
    have hSx := rdh_lower_mem_patch hq₀ hx hx0
    obtain ⟨hdw, hgw⟩ := d.wdiff _ hSx
    have hw : HasFDerivAt w (rbLin (g (rsRefl 0 x))) (rsRefl 0 x) := by
      rw [← hgw, ← rb_fderiv_eq_rbLin]; exact hdw.hasFDerivAt
    have hc := (hw.comp x (rsRefl 0).hasFDerivAt).neg
    rw [rbLin_comp_rsRefl, ← map_neg] at hc
    have hG : rsExtG 0 g x = -rsSt 0 (g (rsRefl 0 x)) := by
      simp [rsExtG, not_le.2 hx0]
    rw [hG]
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds
      (show x ∈ {b : ChartPlane | b 0 < 0} from hx0)] with y hy
    simp [rsExtW, not_le.2 (show y 0 < 0 from hy)]
  · -- face point: glue the one-sided derivatives
    set K := rrClosedPatch q₀ r
    have hxK : x ∈ K := rdh_upper_mem hx hx0.ge
    have hg1 := rdh_g_one_face hq₀ hr d hx hx0
    have hG : rsExtG 0 g x = g x := by simp [rsExtG, hx0]
    rw [hG]
    have hder := rb_hasFDerivWithinAt_of_chartDifferential hq₀.ge hr d.wcont d.wdiff d.gcont x hxK
    have hup : HasFDerivWithinAt (rsExtW 0 w) (rbLin (g x)) K x := by
      refine hder.congr (fun y hy => ?_) ?_
      · show (if 0 ≤ y 0 then w y else -w (rsRefl 0 y)) = w y
        simp only [show (0 : ℝ) ≤ y 0 from hy.2, ↓reduceIte]
      · show (if 0 ≤ x 0 then w x else -w (rsRefl 0 x)) = w x
        simp only [show (0 : ℝ) ≤ x 0 from hxK.2, ↓reduceIte]
    set L : Set ChartPlane := rsRefl 0 ⁻¹' K
    have hRx : rsRefl 0 x = x := rsRefl_face hx0
    have hlow : HasFDerivWithinAt (rsExtW 0 w) (rbLin (g x)) L x := by
      have hder' : HasFDerivWithinAt w (rbLin (g x)) K (rsRefl 0 x) := by rw [hRx]; exact hder
      have hc := (hder'.comp x (rsRefl 0).hasFDerivWithinAt
        (fun y (hy : y ∈ L) => hy)).neg
      rw [rbLin_comp_rsRefl, ← map_neg, rs_neg_rsSt_of_one hg1] at hc
      refine hc.congr (fun y hy => ?_) ?_
      · have hy' : rsRefl 0 y ∈ K := hy
        have hyb : y ∈ closedBall q₀ r := by
          have := hy'.1
          rw [mem_closedBall, rdh_dist_rsRefl_center hq₀] at this
          exact this
        have hy0 : y 0 ≤ 0 := by
          have h2 : 0 ≤ rsRefl 0 y 0 := hy'.2
          rw [rsRefl_apply_zero] at h2
          linarith
        exact rdh_extW_eq_lower d hyb hy0
      · exact rdh_extW_eq_lower d (ball_subset_closedBall hx) hx0.le
    refine (hup.union hlow).hasFDerivAt ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rcases le_or_gt 0 (y 0) with h | h
    · exact Or.inl (rdh_upper_mem hy h)
    · exact Or.inr (rdh_lower_mem hq₀ (ball_subset_closedBall hy) h.le)
  · -- upper half
    have hxP : x ∈ rrPatch q₀ r := ⟨hx, hx0⟩
    obtain ⟨hdw, hgw⟩ := d.wdiff _ hxP
    have hw : HasFDerivAt w (rbLin (g x)) x := by
      rw [← hgw, ← rb_fderiv_eq_rbLin]; exact hdw.hasFDerivAt
    have hG : rsExtG 0 g x = g x := by simp [rsExtG, hx0.le]
    rw [hG]
    refine hw.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show x ∈ {b : ChartPlane | 0 < b 0} from hx0)] with y hy
    simp [rsExtW, (show 0 < y 0 from hy).le]

theorem rdh_extG_continuousOn (hq₀ : q₀ 0 = 0) (hr : 0 < r)
    (d : RDHZeroData lam Lam r δ q₀ a f g w M) : ContinuousOn (rsExtG 0 g) (ball q₀ r) := by
  have hcl1 : closure {x : ChartPlane | 0 ≤ x 0} ⊆ {x | 0 ≤ x 0} :=
    closure_minimal subset_rfl (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  have hcl2 : closure {x : ChartPlane | ¬ 0 ≤ x 0} ⊆ {x | x 0 ≤ 0} :=
    closure_minimal (fun x hx => (not_le.1 hx).le)
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  show ContinuousOn (fun x => if 0 ≤ x 0 then g x else -rsSt 0 (g (rsRefl 0 x))) _
  refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
  · rw [frontier_eq_closure_inter_closure] at hx
    have h1 := hcl1 hx.2.1
    have h2 : x 0 ≤ 0 := hcl2 (by have := hx.2.2; rwa [Set.compl_ofPred] at this)
    have h0 : x 0 = 0 := le_antisymm h2 h1
    rw [rsRefl_face h0, rs_neg_rsSt_of_one (rdh_g_one_face hq₀ hr d hx.1 h0)]
  · exact d.gcont.mono fun x hx => rdh_upper_mem hx.1 (hcl1 hx.2)
  · refine ((rdhP.continuous.comp_continuousOn (d.gcont.comp (rsRefl 0).continuous.continuousOn
      fun x (hx : x ∈ ball q₀ r ∩ closure {a : ChartPlane | ¬ 0 ≤ a 0}) =>
      rdh_lower_mem hq₀ (ball_subset_closedBall hx.1) (hcl2 hx.2))).neg).congr ?_
    intro x _
    simp [rdhP_eq_rsSt]

/-! ### Bounds and measurability of the reflected data -/

theorem rdh_extW_abs_le (hq₀ : q₀ 0 = 0) (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    {x : ChartPlane} (hx : x ∈ ball q₀ r) : |rsExtW 0 w x| ≤ M := by
  unfold rsExtW
  split_ifs with h
  · exact d.wbd x (rdh_upper_mem hx h)
  · rw [abs_neg]; exact d.wbd _ (rdh_lower_mem hq₀ (ball_subset_closedBall hx) (not_le.1 h).le)

theorem rdh_extF_norm_le (hq₀ : q₀ 0 = 0) (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    {x : ChartPlane} (hx : x ∈ ball q₀ r) : ‖rsExtF 0 f x‖ ≤ M := by
  unfold rsExtF
  split_ifs with h
  · exact d.fbd x (rdh_upper_mem hx h)
  · rw [norm_neg, ← rdhP_eq_rsSv, rdh_norm_rdhP]
    exact d.fbd _ (rdh_lower_mem hq₀ (ball_subset_closedBall hx) (not_le.1 h).le)

theorem rdh_extA_ell (hq₀ : q₀ 0 = 0) (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    {x : ChartPlane} (hx : x ∈ ball q₀ r) (η : Covector) :
    lam * ‖η‖ ^ 2 ≤ rdhExtA a x η ⬝ᵥ η := by
  unfold rdhExtA
  split_ifs with h
  · exact d.ell x (rdh_upper_mem hx h) η
  · have := d.ell _ (rdh_lower_mem hq₀ (ball_subset_closedBall hx) (not_le.1 h).le) (rdhP η)
    rw [rdh_norm_rdhP] at this
    show lam * ‖η‖ ^ 2 ≤ rdhP (a (rsRefl 0 x) (rdhP η)) ⬝ᵥ η
    rw [rdh_dot_rdhP]
    exact this

theorem rdh_extA_norm_le (hq₀ : q₀ 0 = 0) (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    {x : ChartPlane} (hx : x ∈ ball q₀ r) : ‖rdhExtA a x‖ ≤ Lam := by
  unfold rdhExtA
  split_ifs with h
  · exact d.abd x (rdh_upper_mem hx h)
  · have hA := d.abd _ (rdh_lower_mem hq₀ (ball_subset_closedBall hx) (not_le.1 h).le)
    have hP := rdh_opNorm_rdhP_le
    have hL : 0 ≤ Lam := (norm_nonneg _).trans hA
    calc ‖(rdhP.comp (a (rsRefl 0 x))).comp rdhP‖
        ≤ ‖rdhP‖ * ‖a (rsRefl 0 x)‖ * ‖rdhP‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * Lam * 1 :=
          mul_le_mul (mul_le_mul hP hA (norm_nonneg _) zero_le_one) hP (norm_nonneg _)
            (by positivity)
      _ = Lam := by ring

theorem rdh_acont (d : RDHZeroData lam Lam r δ q₀ a f g w M) (hδ : ∀ ε : ℝ, 0 < ε → 0 < δ ε) :
    ContinuousOn a (rrClosedPatch q₀ r) :=
  rgh_continuousOn_of_modulus fun ε hε => ⟨δ ε, hδ ε hε, fun x hx y hy hxy =>
    d.amod ε hε x hx y hy hxy⟩

/-- A piecewise function, continuous on the upper part of the ball and on the lower part
through the reflection, is measurable on the ball. -/
theorem rdh_aesm_piecewise {X : Type} [NormedAddCommGroup X]
    {F₁ F₂ : ChartPlane → X} (h₁ : ContinuousOn F₁ (rrClosedPatch q₀ r))
    (h₂ : ContinuousOn F₂ (ball q₀ r ∩ {x | x 0 < 0})) :
    AEStronglyMeasurable (fun x => if 0 ≤ x 0 then F₁ x else F₂ x)
      (volume.restrict (ball q₀ r)) := by
  have hs : MeasurableSet {x : ChartPlane | 0 ≤ x 0} :=
    measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable
  have heq : (fun x => if 0 ≤ x 0 then F₁ x else F₂ x) =
      {x : ChartPlane | 0 ≤ x 0}.piecewise F₁ F₂ := by
    funext x; simp [Set.piecewise]
  rw [heq]
  refine AEStronglyMeasurable.piecewise hs.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict hs]
    exact (h₁.mono fun x (hx : x ∈ {x : ChartPlane | 0 ≤ x 0} ∩ ball q₀ r) =>
      ⟨ball_subset_closedBall hx.2, hx.1⟩).aestronglyMeasurable
      (hs.inter measurableSet_ball)
  · rw [Measure.restrict_restrict hs.compl]
    refine (h₂.mono fun x (hx : x ∈ {x : ChartPlane | 0 ≤ x 0}ᶜ ∩ ball q₀ r) =>
      ⟨hx.2, show x 0 < 0 from not_le.1 hx.1⟩).aestronglyMeasurable
      (hs.compl.inter measurableSet_ball)

theorem rdh_extA_aesm (hq₀ : q₀ 0 = 0) (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    (hδ : ∀ ε : ℝ, 0 < ε → 0 < δ ε) :
    AEStronglyMeasurable (rdhExtA a) (volume.restrict (ball q₀ r)) := by
  have ha := rdh_acont d hδ
  refine rdh_aesm_piecewise ha ?_
  have hR : ContinuousOn (fun x => a (rsRefl 0 x)) (ball q₀ r ∩ {x | x 0 < 0}) :=
    ha.comp (rsRefl 0).continuous.continuousOn fun x hx =>
      rdh_lower_mem hq₀ (ball_subset_closedBall hx.1) (le_of_lt hx.2)
  exact (continuousOn_const.clm_comp hR).clm_comp continuousOn_const

theorem rdh_extF_aesm (hq₀ : q₀ 0 = 0) (d : RDHZeroData lam Lam r δ q₀ a f g w M) :
    AEStronglyMeasurable (rsExtF 0 f) (volume.restrict (ball q₀ r)) := by
  refine rdh_aesm_piecewise d.fcont ?_
  have hR : ContinuousOn (fun x => f (rsRefl 0 x)) (ball q₀ r ∩ {x | x 0 < 0}) :=
    d.fcont.comp (rsRefl 0).continuous.continuousOn fun x hx =>
      rdh_lower_mem hq₀ (ball_subset_closedBall hx.1) (le_of_lt hx.2)
  refine (rdhP.continuous.comp_continuousOn hR).neg.congr fun x _ => ?_
  simp [rdhP_eq_rsSv]

/-! ### The reflected weak equation -/

/-- **The reflected weak equation** on the full ball `B(q₀, r)`. -/
theorem rdh_ext_weak (hq₀ : q₀ 0 = 0) (hr : 0 < r) (hδ : ∀ ε : ℝ, 0 < ε → 0 < δ ε)
    (d : RDHZeroData lam Lam r δ q₀ a f g w M) {χ : ChartPlane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ ball q₀ r) :
    ∫ x, fderiv ℝ χ x (WithLp.toLp 2 (rdhExtA a x (rsExtG 0 g x) + rsExtF 0 f x)) = 0 := by
  set Φ : ChartPlane → ℝ :=
    fun x => fderiv ℝ χ x (WithLp.toLp 2 (rdhExtA a x (rsExtG 0 g x) + rsExtF 0 f x)) with hΦdef
  have hχc : HasCompactSupport χ := (isCompact_closedBall q₀ r).of_isClosed_subset
    (isClosed_tsupport χ) (hχs.trans ball_subset_closedBall)
  have hdχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have ha := rdh_acont d hδ
  -- Integrability of the reflected integrand.
  have hΦ : Integrable Φ := by
    have hsupp : Function.support Φ ⊆ ball q₀ r := fun x hx => by
      by_contra h
      exact hx (by simp [Φ, fderiv_of_notMem_tsupport ℝ fun h' => h (hχs h')])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    have hg : AEStronglyMeasurable (rsExtG 0 g) (volume.restrict (ball q₀ r)) :=
      (rdh_extG_continuousOn hq₀ hr d).aestronglyMeasurable measurableSet_ball
    have hAg : AEStronglyMeasurable (fun x => rdhExtA a x (rsExtG 0 g x))
        (volume.restrict (ball q₀ r)) :=
      (ContinuousLinearMap.id ℝ (Covector →L[ℝ] Covector)).aestronglyMeasurable_comp₂
        (rdh_extA_aesm hq₀ d hδ) hg
    have hV : AEStronglyMeasurable
        (fun x => WithLp.toLp 2 (rdhExtA a x (rsExtG 0 g x) + rsExtF 0 f x) : ChartPlane →
          ChartPlane) (volume.restrict (ball q₀ r)) :=
      (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (hAg.add (rdh_extF_aesm hq₀ d))
    have hm : AEStronglyMeasurable Φ (volume.restrict (ball q₀ r)) :=
      (ContinuousLinearMap.id ℝ (ChartPlane →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        hdχ.aestronglyMeasurable hV
    obtain ⟨Bχ, hBχ⟩ := hdχ.bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
    obtain ⟨Bg, hBg⟩ := hχc.isCompact.exists_bound_of_continuousOn
      ((rdh_extG_continuousOn hq₀ hr d).mono hχs)
    set T : Covector →L[ℝ] ChartPlane :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
    have hT : ∀ ξ : Covector, WithLp.toLp 2 ξ = T ξ := fun ξ => rfl
    set B : ℝ := max Bχ 0 * (‖T‖ * (max Lam 0 * max Bg 0 + M))
    refine IntegrableOn.of_bound measure_ball_lt_top hm B
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
    have hB0 : 0 ≤ B := by positivity
    by_cases hxs : x ∈ tsupport χ
    · have h1 : ‖fderiv ℝ χ x‖ ≤ max Bχ 0 := (hBχ x).trans (le_max_left _ _)
      have h2 : ‖rdhExtA a x (rsExtG 0 g x) + rsExtF 0 f x‖ ≤ max Lam 0 * max Bg 0 + M := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (rdh_extF_norm_le hq₀ d hx))
        exact ((rdhExtA a x).le_opNorm _).trans (mul_le_mul
          ((rdh_extA_norm_le hq₀ d hx).trans (le_max_left _ _))
          ((hBg x hxs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      calc ‖Φ x‖ ≤ ‖fderiv ℝ χ x‖ *
            ‖WithLp.toLp 2 (rdhExtA a x (rsExtG 0 g x) + rsExtF 0 f x)‖ := by
            simp only [Φ]; exact (fderiv ℝ χ x).le_opNorm _
        _ ≤ max Bχ 0 * (‖T‖ * (max Lam 0 * max Bg 0 + M)) := by
            rw [hT]
            exact mul_le_mul h1 ((T.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (norm_nonneg _)
              (le_max_right _ _)
    · simp [Φ, fderiv_of_notMem_tsupport ℝ hxs, hB0]
  rw [rs_integral_split_refl 0 hΦ]
  have hχd : ∀ z, HasFDerivAt χ (fderiv ℝ χ z) z := fun z =>
    (hχ.differentiable (by simp) z).hasFDerivAt
  have hpt : ∀ y ∈ {y : ChartPlane | 0 < y 0}, Φ y + Φ (rsRefl 0 y) =
      fderiv ℝ (fun z => χ z - χ (rsRefl 0 z)) y (WithLp.toLp 2 (a y (g y) + f y)) := by
    intro y hy
    have hy0 : 0 < y 0 := hy
    have hSy0 : ¬ 0 ≤ rsRefl 0 y 0 := by simp [rsRefl_apply_zero, hy0]
    have hφd : HasFDerivAt (fun z => χ z - χ (rsRefl 0 z))
        (fderiv ℝ χ y - (fderiv ℝ χ (rsRefl 0 y)).comp (rsRefl 0)) y :=
      (hχd y).sub ((hχd (rsRefl 0 y)).comp y (rsRefl 0).hasFDerivAt)
    have hA1 : rdhExtA a y = a y := by simp [rdhExtA, hy0.le]
    have hG1 : rsExtG 0 g y = g y := by simp [rsExtG, hy0.le]
    have hF1 : rsExtF 0 f y = f y := by simp [rsExtF, hy0.le]
    have hV2 : WithLp.toLp 2 (rdhExtA a (rsRefl 0 y) (rsExtG 0 g (rsRefl 0 y)) +
        rsExtF 0 f (rsRefl 0 y)) = -(rsRefl 0 (WithLp.toLp 2 (a y (g y) + f y))) := by
      simp only [rdhExtA, rsExtG, rsExtF, hSy0, ↓reduceIte, rsRefl_invol]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← rdhP_eq_rsSt,
        map_neg, rdhP_invol, map_neg, map_neg, rdhP_eq_rsSv, rs_neg_rsSv_add, WithLp.toLp_neg,
        rsRefl_toLp]
    simp only [Φ]
    rw [hA1, hG1, hF1, hV2, hφd.fderiv, map_neg, sub_apply, ContinuousLinearMap.comp_apply]
    ring
  have hPm : MeasurableSet {y : ChartPlane | 0 < y 0} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 0).measurable
  rw [setIntegral_congr_fun hPm hpt]
  have hφ : ContDiff ℝ ∞ (fun z => χ z - χ (rsRefl 0 z)) := hχ.sub (hχ.comp (rsRefl 0).contDiff)
  have hφs : tsupport (fun z => χ z - χ (rsRefl 0 z)) ⊆ ball q₀ r := by
    have hKc : IsClosed (tsupport χ ∪ rsRefl 0 '' tsupport χ) :=
      (hχc.isCompact.union (hχc.isCompact.image (rsRefl 0).continuous)).isClosed
    have hsK : tsupport (fun z => χ z - χ (rsRefl 0 z)) ⊆ tsupport χ ∪ rsRefl 0 '' tsupport χ :=
      closure_minimal (fun y hy => by
        by_contra hyK
        have h1 : y ∉ tsupport χ := fun h => hyK (Or.inl h)
        have h2 : rsRefl 0 y ∉ tsupport χ := fun h => hyK (Or.inr ⟨rsRefl 0 y, h, rsRefl_invol 0 y⟩)
        exact hy (by simp [image_eq_zero_of_notMem_tsupport h1,
          image_eq_zero_of_notMem_tsupport h2])) hKc
    refine hsK.trans (union_subset hχs ?_)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball, rdh_dist_rsRefl_center hq₀]
    exact mem_ball.1 (hχs hz)
  have hφ0 : ∀ x : ChartPlane, x 0 = 0 → (fun z => χ z - χ (rsRefl 0 z)) x = 0 := fun x hx => by
    simp [rsRefl_face hx]
  have hU : ContinuousOn (fun x => WithLp.toLp 2 (a x (g x) + f x) : ChartPlane → ChartPlane)
      (rrClosedPatch q₀ r) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn ((ha.clm_apply d.gcont).add d.fcont)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := rrPatch q₀ r) hPm
    (fun x (hx : x ∈ rrPatch q₀ r) => hx.2) fun x hx => ?_]
  · exact rs_weak_of_face_vanishing hU (fun ψ hψ hψs => d.weak ψ hψ hψs) hφ hφs hφ0
  · have hx1 : x ∉ tsupport (fun z => χ z - χ (rsRefl 0 z)) := fun h => hx.2 ⟨hφs h, hx.1⟩
    simp [fderiv_of_notMem_tsupport ℝ hx1]

/-! ### The core premise from the interior premise -/

/-- **The core premise from the interior premise**: at an interior centre the patch is a ball;
at a face centre the odd reflection is a solution on the full ball. -/
theorem reconstructionFlatDivergenceHolderCorePremise_of_interior
    (hI : ReconstructionDivHolderInteriorPremise) :
    ReconstructionFlatDivergenceHolderCorePremise := by
  intro lam Lam r δ hlam hr hδ
  obtain ⟨α, hα, hα1, C, hC⟩ := hI lam Lam r hlam hr
  refine ⟨α, hα, hα1, C, ?_⟩
  intro q₀ a f g w M hq₀ d
  have ha := rdh_acont d hδ
  rcases hq₀ with hq₀ | hq₀
  · -- face centre: reflect
    have hH := hC q₀ (rdhExtA a) (rsExtF 0 f) (rsExtG 0 g) (rsExtW 0 w) M
      (fun q hq η => rdh_extA_ell hq₀ d hq η) (fun q hq => rdh_extA_norm_le hq₀ d hq)
      (rdh_extA_aesm hq₀ d hδ) (rdh_extF_aesm hq₀ d) (fun q hq => rdh_extF_norm_le hq₀ d hq)
      (fun q hq => rdh_extW_abs_le hq₀ d hq)
      (fun q hq => ⟨(rdh_extW_hasFDerivAt hq₀ hr d hq).differentiableAt, by
        funext i
        simp only [chartDifferential]
        rw [(rdh_extW_hasFDerivAt hq₀ hr d hq).fderiv]
        exact rbLin_apply_basis _ i⟩)
      (rdh_extG_continuousOn hq₀ hr d) (fun χ hχ hχs => rdh_ext_weak hq₀ hr hδ d hχ hχs)
    intro x hx y hy
    have hE : ∀ z ∈ rrClosedPatch q₀ (r / 2), rsExtW 0 w z = w z := fun z hz => by
      simp [rsExtW, show (0 : ℝ) ≤ z 0 from hz.2]
    rw [← hE x hx, ← hE y hy]
    exact hH x hx.1 y hy.1
  · -- interior ball
    have hcoord : ∀ x ∈ closedBall q₀ r, 0 ≤ x 0 := fun x hx => by
      have h1 := rs_abs_coord_le_dist x q₀ 0
      have h2 := mem_closedBall.1 hx
      have h3 := (abs_le.1 (h1.trans h2)).1
      linarith
    have hball : ∀ x ∈ ball q₀ r, x ∈ rrPatch q₀ r := fun x hx => by
      refine ⟨hx, ?_⟩
      have h1 := rs_abs_coord_le_dist x q₀ 0
      have h2 := mem_ball.1 hx
      have h3 := (abs_lt.1 (h1.trans_lt h2)).1
      show 0 < x 0
      linarith
    have hK : ∀ x ∈ ball q₀ r, x ∈ rrClosedPatch q₀ r := fun x hx =>
      ⟨ball_subset_closedBall hx, hcoord x (ball_subset_closedBall hx)⟩
    have hH := hC q₀ a f g w M (fun q hq η => d.ell q (hK q hq) η)
      (fun q hq => d.abd q (hK q hq))
      ((ha.mono fun x hx => hK x hx).aestronglyMeasurable measurableSet_ball)
      ((d.fcont.mono fun x hx => hK x hx).aestronglyMeasurable measurableSet_ball)
      (fun q hq => d.fbd q (hK q hq)) (fun q hq => d.wbd q (hK q hq))
      (fun q hq => d.wdiff q (hball q hq)) (d.gcont.mono fun x hx => hK x hx)
      (fun χ hχ hχs => by
        have hzero : ∀ q, q ∉ rrPatch q₀ r →
            fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q)) = 0 :=
          fun q hq => by simp [fderiv_of_notMem_tsupport ℝ fun h' => hq (hball q (hχs h'))]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
        exact d.weak χ hχ fun q hq => hball q (hχs hq))
    exact hH.mono fun x hx => hx.1

/-- **The flat divergence `C^α` premise from the interior premise.** -/
theorem reconstructionFlatDivergenceHolderPremise_of_interior
    (hI : ReconstructionDivHolderInteriorPremise) :
    ReconstructionFlatDivergenceHolderPremise :=
  reconstructionFlatDivergenceHolderPremise_of_core
    (reconstructionFlatDivergenceHolderCorePremise_of_interior hI)

end PLaplaceGenus

#print axioms PLaplaceGenus.rdh_g_one_face
#print axioms PLaplaceGenus.rdh_extW_hasFDerivAt
#print axioms PLaplaceGenus.rdh_extG_continuousOn
#print axioms PLaplaceGenus.rdh_extA_aesm
#print axioms PLaplaceGenus.rdh_extF_aesm
#print axioms PLaplaceGenus.rdh_extA_norm_le
#print axioms PLaplaceGenus.rdh_extA_ell
#print axioms PLaplaceGenus.rdh_ext_weak
#print axioms PLaplaceGenus.reconstructionFlatDivergenceHolderCorePremise_of_interior
#print axioms PLaplaceGenus.reconstructionFlatDivergenceHolderPremise_of_interior
