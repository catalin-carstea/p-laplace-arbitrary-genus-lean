import CauchyKernelIntegralNormCompact
import CauchyTransformSmoothConj
import HolChartForms
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Planar compactness of the Cauchy operator `L¹ → L^{3/2}` and the conjugate Pompeiu formula

* `measurable_cauchyOp`, `measurable_truncOp` : measurability of the (truncated) Cauchy operators
  on measurable data.
* `exists_truncOp_net` : (Arzelà–Ascoli) for `ε > 0` the truncated outputs `L_ε f`, `f` supported
  in a closed ball `B` with `‖f‖₁ ≤ 1`, form a totally bounded family in the sup norm on `B`.
* `exists_cauchyOp_net` : **compactness of `L : L¹(B) → L^{3/2}(B)`** in the form of total
  boundedness of the image of the unit ball: for every `δ > 0` there are finitely many measurable
  functions `g` such that every such `L f` is within `δ` of one of them in `L^{3/2}(B)`. The proof
  is the paper's: the omitted kernel costs `(4π)^{2/3} ε^{1/3}` (`eLpNorm_cauchyOp_sub_truncOp_le`)
  and the truncated operator is compact into `C(B)`.
* `exists_cauchyOp_net_of_le` : the same for `‖f‖₁ ≤ M`.
* `HasCompactSupport.cauchyTransformConj_dz` : **conjugate Pompeiu formula** `L̄ (∂u) = u` for
  compactly supported `C¹` functions `u`.
-/

open MeasureTheory Set Metric Filter ComplexConjugate
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

/-! ### Measurability -/

theorem one_le_three_halves : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

theorem measurable_cauchyOp {f : ℂ → ℂ} (hf : Measurable f) : Measurable (cauchyOp f) := by
  have h : StronglyMeasurable (Function.uncurry fun z w : ℂ => (z - w)⁻¹ * f w) :=
    (measurable_cauchyKernel.mul (hf.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

theorem measurable_truncOp (ε : ℝ) {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (truncOp ε f) := by
  have h : StronglyMeasurable (Function.uncurry fun z w : ℂ => truncKernel ε z w * f w) :=
    ((measurable_truncKernel ε).mul (hf.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

/-! ### Extension by zero of a bounded continuous function on a closed ball -/

open Classical in
/-- Extension by zero of a function on the closed ball. -/
def ballExt {c : ℂ} {R : ℝ} (u : closedBall c R →ᵇ ℂ) (z : ℂ) : ℂ :=
  if h : z ∈ closedBall c R then u ⟨z, h⟩ else 0

theorem continuousOn_ballExt {c : ℂ} {R : ℝ} (u : closedBall c R →ᵇ ℂ) :
    ContinuousOn (ballExt u) (closedBall c R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall c R).domRestrict (ballExt u) = u := by
    funext z
    simp only [Set.domRestrict_apply, ballExt, z.2, dite_true]
  rw [h]
  exact u.continuous

theorem measurable_ballExt {c : ℂ} {R : ℝ} (u : closedBall c R →ᵇ ℂ) :
    Measurable (ballExt u) := by
  classical
  have h : ballExt u = (closedBall c R).piecewise (ballExt u) 0 := by
    funext z
    by_cases hz : z ∈ closedBall c R
    · simp [hz]
    · simp [hz, ballExt]
  rw [h]
  exact (continuousOn_ballExt u).measurable_piecewise continuousOn_const measurableSet_closedBall

/-! ### Arzelà–Ascoli for the truncated operator -/

/-- The truncated output on the ball, as a bounded continuous function. -/
def truncBCF {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ) (f : unitSupportedFamily c R) :
    closedBall c R →ᵇ ℂ :=
  haveI : CompactSpace (closedBall c R) := isCompact_iff_compactSpace.1 (isCompact_closedBall c R)
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => truncOp ε f.1 (z : ℂ), (truncOp_family_equicontinuous hε c R).continuous f⟩

@[simp]
theorem truncBCF_apply {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ) (f : unitSupportedFamily c R)
    (z : closedBall c R) : truncBCF hε c R f z = truncOp ε f.1 z :=
  rfl

/-- **Arzelà–Ascoli**: the truncated outputs form a totally bounded family in `C(B)`. -/
theorem exists_truncOp_net {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : Finset (ℂ → ℂ), (∀ g ∈ N, Measurable g ∧ ContinuousOn g (closedBall c R)) ∧
      ∀ f : unitSupportedFamily c R, ∃ g ∈ N, ∀ z ∈ closedBall c R,
        ‖truncOp ε f.1 z - g z‖ < η := by
  have : CompactSpace (closedBall c R) := isCompact_iff_compactSpace.1 (isCompact_closedBall c R)
  set A : Set (closedBall c R →ᵇ ℂ) := range (truncBCF hε c R) with hA
  have hin : ∀ (u : closedBall c R →ᵇ ℂ) (z : closedBall c R), u ∈ A →
      u z ∈ closedBall (0 : ℂ) (2 / ε) := by
    rintro u z ⟨f, rfl⟩
    rw [mem_closedBall, dist_zero_right, truncBCF_apply]
    exact truncOp_family_bounded hε c R f z
  have heq : Equicontinuous ((↑) : A → closedBall c R → ℂ) := by
    have h := (truncOp_family_equicontinuous hε c R).comp (fun a : A => a.2.choose)
    convert h using 1
    funext a z
    have hs := a.2.choose_spec
    simp only [Function.comp_apply]
    rw [← truncBCF_apply hε]
    exact (DFunLike.congr_fun hs z).symm
  have hcpt := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) (2 / ε))
    (isCompact_closedBall _ _) A hin heq
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 hcpt.totallyBounded η hη
  classical
  refine ⟨htf.toFinset.image ballExt, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨measurable_ballExt u, continuousOn_ballExt u⟩
  · intro f
    have hmem : truncBCF hε c R f ∈ closure A := subset_closure ⟨f, rfl⟩
    obtain ⟨u, hu, hfu⟩ := mem_iUnion₂.1 (hcov hmem)
    refine ⟨ballExt u, Finset.mem_image.2 ⟨u, htf.mem_toFinset.2 hu, rfl⟩, fun z hz => ?_⟩
    have h1 : dist (truncBCF hε c R f ⟨z, hz⟩) (u ⟨z, hz⟩) < η :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) (mem_ball.1 hfu)
    rw [dist_eq_norm, truncBCF_apply] at h1
    simpa [ballExt, hz] using h1

/-! ### Compactness of `L¹(B) → L^{3/2}(B)` -/

theorem exists_eps_trunc {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, (4 * Real.pi) ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) ≤ δ := by
  set a : ℝ := (4 * Real.pi) ^ (2 / 3 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(δ / a) ^ (3 : ℕ), by positivity, le_of_eq ?_⟩
  have h : ((δ / a) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = δ / a := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [h]
  field_simp

/-- **Compactness of the planar Cauchy operator `L¹(B) → L^{3/2}(B)`**, as total boundedness of the
image of the unit ball of `L¹`-data supported in `B = closedBall c R`. -/
theorem exists_cauchyOp_net (c : ℂ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ℂ → ℂ), (∀ g ∈ N, Measurable g) ∧
      ∀ f : ℂ → ℂ, Integrable f → (∀ w ∉ closedBall c R, f w = 0) → ∫ w, ‖f w‖ ≤ 1 →
        ∃ g ∈ N, eLpNorm (fun z => cauchyOp f z - g z) (3 / 2)
          (volume.restrict (closedBall c R)) ≤ ENNReal.ofReal δ := by
  obtain ⟨ε, hε, hεδ⟩ := exists_eps_trunc (half_pos hδ)
  set V : ℝ := (volume (closedBall c R)).toReal with hV
  have hVt : volume (closedBall c R) ≠ ⊤ := (isCompact_closedBall c R).measure_ne_top
  set η : ℝ := δ / 2 / (V ^ (2 / 3 : ℝ) + 1) with hη
  have hV0 : 0 ≤ V ^ (2 / 3 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hNm, hN⟩ := exists_truncOp_net hε c R hη0
  refine ⟨N, fun g hg => (hNm g hg).1, fun f hf hsupp hf1 => ?_⟩
  obtain ⟨g, hgN, hg⟩ := hN ⟨f, hf, hsupp, hf1⟩
  refine ⟨g, hgN, ?_⟩
  have hL1 : ∫⁻ w, ‖f w‖ₑ ≤ 1 := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hf]
    simpa using ENNReal.ofReal_le_ofReal hf1
  -- the omitted kernel
  have h1 : eLpNorm (fun z => cauchyOp f z - truncOp ε f z) (3 / 2)
      (volume.restrict (closedBall c R)) ≤ ENNReal.ofReal (δ / 2) := by
    refine (eLpNorm_cauchyOp_sub_truncOp_le hε _ hf).trans ?_
    calc ENNReal.ofReal ((4 * Real.pi) ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ)) * ∫⁻ w, ‖f w‖ₑ
        ≤ ENNReal.ofReal (δ / 2) * 1 := mul_le_mul' (ENNReal.ofReal_le_ofReal hεδ) hL1
      _ = ENNReal.ofReal (δ / 2) := mul_one _
  -- the retained kernel
  have h2 : eLpNorm (fun z => truncOp ε f z - g z) (3 / 2)
      (volume.restrict (closedBall c R)) ≤ ENNReal.ofReal (δ / 2) := by
    have hcont : ContinuousOn (truncOp ε f) (closedBall c R) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (truncOp_family_equicontinuous hε c R).continuous ⟨f, hf, hsupp, hf1⟩
    have hmeas : AEStronglyMeasurable (fun z => truncOp ε f z - g z)
        (volume.restrict (closedBall c R)) :=
      (hcont.sub (hNm g hgN).2).aestronglyMeasurable measurableSet_closedBall
    refine (eLpNorm_le_of_ae_bound hmeas
      ((ae_restrict_iff' measurableSet_closedBall).2
        (Eventually.of_forall fun z hz => (hg z hz).le))).trans ?_
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hVt, ← hV,
      show (3 / 2 : ℝ≥0∞).toReal⁻¹ = 2 / 3 by
        rw [toReal_three_halves]; norm_num,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ← ENNReal.ofReal_mul hV0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hη, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsum : (fun z => cauchyOp f z - g z) =
      (fun z => cauchyOp f z - truncOp ε f z) + fun z => truncOp ε f z - g z := by
    funext z; simp
  rw [hsum]
  refine (eLpNorm_add_le one_le_three_halves).trans ?_
  calc eLpNorm (fun z => cauchyOp f z - truncOp ε f z) (3 / 2) (volume.restrict (closedBall c R)) +
        eLpNorm (fun z => truncOp ε f z - g z) (3 / 2) (volume.restrict (closedBall c R))
      ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

theorem cauchyOp_smul (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    cauchyOp (fun w => a * f w) z = a * cauchyOp f z := by
  simp only [cauchyOp]
  rw [← integral_const_mul]
  congr 1
  funext w
  ring

/-- **Compactness of `L¹(B) → L^{3/2}(B)`** for data of `L¹` norm at most `M`. -/
theorem exists_cauchyOp_net_of_le (c : ℂ) (R : ℝ) {M : ℝ} (hM : 0 < M) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N : Finset (ℂ → ℂ), (∀ g ∈ N, Measurable g) ∧
      ∀ f : ℂ → ℂ, Integrable f → (∀ w ∉ closedBall c R, f w = 0) → ∫ w, ‖f w‖ ≤ M →
        ∃ g ∈ N, eLpNorm (fun z => cauchyOp f z - g z) (3 / 2)
          (volume.restrict (closedBall c R)) ≤ ENNReal.ofReal δ := by
  obtain ⟨N, hNm, hN⟩ := exists_cauchyOp_net c R (δ := δ / M) (by positivity)
  classical
  refine ⟨N.image fun g z => (M : ℂ) * g z, ?_, fun f hf hsupp hfM => ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    exact measurable_const.mul (hNm g' hg')
  · have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    obtain ⟨g, hgN, hg⟩ := hN (fun w => (M : ℂ)⁻¹ * f w) (hf.const_mul _)
      (fun w hw => by simp [hsupp w hw]) (by
        simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le]
        rw [integral_const_mul, inv_mul_le_iff₀ hM, mul_one]
        exact hfM)
    refine ⟨fun z => (M : ℂ) * g z, Finset.mem_image.2 ⟨g, hgN, rfl⟩, ?_⟩
    have h : (fun z => cauchyOp f z - (M : ℂ) * g z) =
        (M : ℂ) • fun z => cauchyOp (fun w => (M : ℂ)⁻¹ * f w) z - g z := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, cauchyOp_smul, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hM', one_mul]
    rw [h, eLpNorm_const_smul]
    calc ‖(M : ℂ)‖ₑ * eLpNorm (fun z => cauchyOp (fun w => (M : ℂ)⁻¹ * f w) z - g z) (3 / 2)
          (volume.restrict (closedBall c R))
        ≤ ENNReal.ofReal M * ENNReal.ofReal (δ / M) := by
          gcongr
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM.le]
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul hM.le]
          congr 1
          field_simp

/-! ### The conjugate Pompeiu formula -/

/-- `∂ u = conj (∂̄ (conj u))`. -/
theorem wirtingerDeriv_eq_conj_conjWirtingerDeriv_conj {u : ℂ → ℂ} {x : ℂ}
    (hu : DifferentiableAt ℝ u x) :
    TauCeti.wirtingerDeriv u x 1 =
      conj (TauCeti.conjWirtingerDeriv (fun z => conj (u z)) x 1) := by
  have hd : DifferentiableAt ℝ (fun z => conj (u z)) x :=
    (Complex.conjCLE.differentiableAt).comp x hu
  have h := wirtingerDeriv_conj_apply_one hd
  simp only [Complex.conj_conj] at h
  exact h

/-- **Conjugate Pompeiu formula** `L̄ (∂ u) = u` for compactly supported `C¹` functions. -/
theorem _root_.HasCompactSupport.cauchyTransformConj_dz {u : ℂ → ℂ} (hc : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (w : ℂ) : cauchyTransformConj (dz u) w = u w := by
  have hcu : HasCompactSupport (fun z => conj (u z)) := hc.comp_left (g := conj) (map_zero _)
  have hcd : ContDiff ℝ 1 (fun z => conj (u z)) := Complex.conjCLE.contDiff.comp hu
  have h := hcu.cauchyTransform_conjWirtingerDeriv hcd w
  have hfun : (fun z => conj (dz u z)) =
      fun z => TauCeti.conjWirtingerDeriv (fun z => conj (u z)) z 1 := by
    funext z
    rw [dz, wirtingerDeriv_eq_conj_conjWirtingerDeriv_conj
      (hu.differentiable (by norm_num) z), Complex.conj_conj]
  rw [cauchyTransformConj, hfun, h, Complex.conj_conj]

end PLaplaceGenus

#print axioms PLaplaceGenus.measurable_cauchyOp
#print axioms PLaplaceGenus.exists_truncOp_net
#print axioms PLaplaceGenus.exists_cauchyOp_net
#print axioms PLaplaceGenus.exists_cauchyOp_net_of_le
#print axioms HasCompactSupport.cauchyTransformConj_dz
