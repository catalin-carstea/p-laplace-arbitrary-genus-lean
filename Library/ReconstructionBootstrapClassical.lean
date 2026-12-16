import ReconstructionBootstrapHolder

/-!
# Reconstruction, task 2: patch geometry and the classical divergence equation

Ingredients of the Schauder bootstrap (`ReconstructionBootstrapSmooth`), all ours:

* the closed patch `K = closedBall q₀ r ∩ {0 ≤ q 0}` is convex, has unique derivatives, has
  diameter at most `2 r`, lies in the closure of the open patch `O`, and is a neighbourhood of
  `q₀` within the closed half plane;
* `rb_hasFDerivWithinAt_of_chartDifferential`: a function continuous on `K` and differentiable
  on `O`, whose gradient extends continuously to `K`, is differentiable within `K` at every
  point of `K`, with derivative read from the extended gradient;
* `rb_contDiffOn_succ_of_gradient`: if moreover the gradient is `C^n` on `K`, the function is
  `C^{n+1}` on `K`;
* `rb_div_eq_zero_of_weak`: a `C¹` vector field on an open set, weakly divergence free against
  smooth compactly supported tests, is classically divergence free (integration by parts and
  the fundamental lemma of the calculus of variations).
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The interior point `q₀ + (r/2) e₀` of the patch. -/
theorem rb_center_mem_rrPatch {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r) :
    q₀ + (r / 2) • EuclideanSpace.single 0 1 ∈ rrPatch q₀ r := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · change 0 < (q₀ + (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    simp only [↓reduceIte, mul_one]
    linarith

theorem rb_convex_rrClosedPatch (q₀ : ChartPlane) (r : ℝ) : Convex ℝ (rrClosedPatch q₀ r) :=
  (convex_closedBall q₀ r).inter
    (convex_halfSpace_ge (f := fun q : ChartPlane => q 0)
      (EuclideanSpace.proj (0 : Fin 2) : ChartPlane →L[ℝ] ℝ).isLinear 0)

theorem rb_convex_rrPatch (q₀ : ChartPlane) (r : ℝ) : Convex ℝ (rrPatch q₀ r) :=
  (convex_ball q₀ r).inter
    (convex_halfSpace_gt (f := fun q : ChartPlane => q 0)
      (EuclideanSpace.proj (0 : Fin 2) : ChartPlane →L[ℝ] ℝ).isLinear 0)

theorem rb_isClosed_rrClosedPatch (q₀ : ChartPlane) (r : ℝ) : IsClosed (rrClosedPatch q₀ r) :=
  isClosed_closedBall.inter (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))

theorem rb_isCompact_rrClosedPatch (q₀ : ChartPlane) (r : ℝ) :
    IsCompact (rrClosedPatch q₀ r) :=
  (isCompact_closedBall q₀ r).inter_right (isClosed_le continuous_const
    (PiLp.continuous_apply 2 _ 0))

theorem rb_uniqueDiffOn_rrClosedPatch {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0)
    (hr : 0 < r) : UniqueDiffOn ℝ (rrClosedPatch q₀ r) :=
  uniqueDiffOn_convex (rb_convex_rrClosedPatch q₀ r)
    ⟨_, interior_mono (rrPatch_subset_rrClosedPatch q₀ r)
      ((isOpen_rrPatch q₀ r).interior_eq.symm ▸ rb_center_mem_rrPatch hq₀ hr)⟩

theorem rb_dist_le_rrClosedPatch {q₀ : ChartPlane} {r : ℝ} (hr : 0 < r) :
    ∀ x ∈ rrClosedPatch q₀ r, ∀ y ∈ rrClosedPatch q₀ r,
      dist x y ≤ ((2 * r).toNNReal : ℝ) := by
  intro x hx y hy
  rw [Real.coe_toNNReal _ (by positivity)]
  calc dist x y ≤ dist x q₀ + dist q₀ y := dist_triangle _ _ _
    _ ≤ r + r := add_le_add hx.1 (by rw [dist_comm]; exact hy.1)
    _ = 2 * r := by ring

/-- The closed patch lies in the closure of the open patch. -/
theorem rb_rrClosedPatch_subset_closure {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0)
    (hr : 0 < r) : rrClosedPatch q₀ r ⊆ closure (rrPatch q₀ r) := by
  intro q hq
  set c := q₀ + (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hc := rb_center_mem_rrPatch hq₀ hr
  have hmem : ∀ t ∈ Ioc (0 : ℝ) 1, q + t • (c - q) ∈ rrPatch q₀ r := by
    intro t ht
    have hq' : q + t • (c - q) = (1 - t) • q + t • c := by module
    rw [hq']
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have : (1 - t) • q + t • c - q₀ = (1 - t) • (q - q₀) + t • (c - q₀) := by module
      rw [this]
      have h1 : ‖q - q₀‖ ≤ r := by rw [← dist_eq_norm]; exact hq.1
      have h2 : ‖c - q₀‖ < r := by rw [← dist_eq_norm]; exact hc.1
      calc ‖(1 - t) • (q - q₀) + t • (c - q₀)‖
          ≤ ‖(1 - t) • (q - q₀)‖ + ‖t • (c - q₀)‖ := norm_add_le _ _
        _ = (1 - t) * ‖q - q₀‖ + t * ‖c - q₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht.2]), abs_of_pos ht.1]
        _ < (1 - t) * r + t * r := by
          have := mul_lt_mul_of_pos_left h2 ht.1
          nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
        _ = r := by ring
    · change 0 < ((1 - t) • q + t • c) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h0 : (0 : ℝ) ≤ q 0 := hq.2
      have hc0 : (0 : ℝ) < c 0 := hc.2
      nlinarith [ht.1, ht.2]
  have htend : Tendsto (fun t : ℝ => q + t • (c - q)) (𝓝[>] 0) (𝓝 q) := by
    have : Tendsto (fun t : ℝ => q + t • (c - q)) (𝓝 0) (𝓝 (q + (0 : ℝ) • (c - q))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht using hmem t ht

theorem rb_rrClosedPatch_mem_nhdsWithin {q₀ : ChartPlane} {r : ℝ} (hr : 0 < r) : rrClosedPatch q₀ r ∈ 𝓝[{q : ChartPlane | 0 ≤ q 0}] q₀ := by
  rw [mem_nhdsWithin]
  exact ⟨ball q₀ r, isOpen_ball, mem_ball_self hr,
    fun q hq => ⟨ball_subset_closedBall hq.1, hq.2⟩⟩

/-- The linear map reading a covector as a differential. -/
def rbLin : Covector →L[ℝ] (ChartPlane →L[ℝ] ℝ) :=
  (innerSL ℝ : ChartPlane →L[ℝ] ChartPlane →L[ℝ] ℝ).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap

set_option linter.unusedSimpArgs false in
theorem rbLin_apply_basis (ξ : Covector) (i : Fin 2) : rbLin ξ (e i) = ξ i := by
  simp [rbLin, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

theorem rb_fderiv_eq_rbLin (u : ChartPlane → ℝ) (q : ChartPlane) :
    fderiv ℝ u q = rbLin (chartDifferential u q) := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_
  simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, rbLin_apply_basis]
  rfl

/-- A function continuous on the closed patch, differentiable on the open patch with a gradient
that extends continuously to the closed patch, is differentiable within the closed patch. -/
theorem rb_hasFDerivWithinAt_of_chartDifferential {u : ChartPlane → ℝ}
    {v : ChartPlane → Covector} {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    (hu : ContinuousOn u (rrClosedPatch q₀ r))
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : ContinuousOn v (rrClosedPatch q₀ r)) :
    ∀ q ∈ rrClosedPatch q₀ r, HasFDerivWithinAt u (rbLin (v q)) (rrClosedPatch q₀ r) q := by
  intro q hq
  have hsub := rb_rrClosedPatch_subset_closure hq₀ hr
  have hcl : closure (rrPatch q₀ r) ⊆ rrClosedPatch q₀ r :=
    (rb_isClosed_rrClosedPatch q₀ r).closure_subset_iff.2 (rrPatch_subset_rrClosedPatch q₀ r)
  refine (hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hdu y hy).1.differentiableWithinAt) (rb_convex_rrPatch q₀ r)
    (isOpen_rrPatch q₀ r) (fun y hy => (hu y (hcl hy)).mono (rrPatch_subset_rrClosedPatch q₀ r))
    ?_).mono hsub
  have h1 : Tendsto (fun y => rbLin (v y)) (𝓝[rrPatch q₀ r] q) (𝓝 (rbLin (v q))) :=
    (rbLin.continuous.tendsto (v q)).comp
      ((hv q hq).mono (rrPatch_subset_rrClosedPatch q₀ r))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [rb_fderiv_eq_rbLin, (hdu y hy).2]

/-- If the gradient is moreover `C^n` on the closed patch, the function is `C^{n+1}` there. -/
theorem rb_contDiffOn_succ_of_gradient {u : ChartPlane → ℝ}
    {v : ChartPlane → Covector} {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    (hu : ContinuousOn u (rrClosedPatch q₀ r))
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (n : ℕ) (hvn : ContDiffOn ℝ n v (rrClosedPatch q₀ r)) :
    ContDiffOn ℝ (n + 1 : ℕ) u (rrClosedPatch q₀ r) := by
  have hder := rb_hasFDerivWithinAt_of_chartDifferential hq₀ hr hu hdu hvn.continuousOn
  have hU := rb_uniqueDiffOn_rrClosedPatch hq₀ hr
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
  refine ⟨fun q hq => (hder q hq).differentiableWithinAt, by simp, ?_⟩
  refine (rbLin.contDiff.comp_contDiffOn hvn).congr fun q hq => ?_
  exact (hder q hq).fderivWithin (hU q hq)

theorem rb_toLp_eq_sum (ξ : Covector) : WithLp.toLp 2 ξ = ∑ i, ξ i • e i := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_two, EuclideanSpace.basisFun_apply]

theorem rb_integrable_of_tsupport {φ : ChartPlane → ℝ} (hφc : HasCompactSupport φ)
    {h : ChartPlane → ℝ} (hh : ContinuousOn h (tsupport φ)) (h0 : ∀ x ∉ tsupport φ, h x = 0) :
    Integrable h := by
  have hint := hh.integrableOn_compact (μ := volume) hφc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hint
  by_contra hns
  exact hx (h0 x hns)

/-- **Classical divergence equation from the weak one.** A `C¹` covector field on an open set,
weakly divergence free against smooth compactly supported tests, has zero classical
divergence. -/
theorem rb_div_eq_zero_of_weak {O : Set ChartPlane} (hO : IsOpen O) {F : ChartPlane → Covector}
    {DF : ChartPlane → ChartPlane →L[ℝ] Covector} (hF : ∀ x ∈ O, HasFDerivAt F (DF x) x)
    (hDF : ContinuousOn DF O)
    (hweak : ∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x in O, fderiv ℝ φ x (WithLp.toLp 2 (F x))) = 0) :
    ∀ x ∈ O, ∑ i, DF x (e i) i = 0 := by
  set g : ChartPlane → ℝ := fun x => ∑ i, DF x (e i) i with hgdef
  have hDFi (i : Fin 2) : ContinuousOn (fun x => DF x (e i) i) O :=
    (continuous_apply i).comp_continuousOn (hDF.clm_apply continuousOn_const)
  have hg : ContinuousOn g O := continuousOn_finsetSum _ fun i _ => hDFi i
  have hFc : ContinuousOn F O := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hFi (i : Fin 2) : ContinuousOn (fun x => F x i) O :=
    (continuous_apply i).comp_continuousOn hFc
  have hcomp (i : Fin 2) : ∀ x ∈ O, HasFDerivAt (fun y => F y i)
      ((ContinuousLinearMap.proj i).comp (DF x)) x :=
    fun x hx => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp x (hF x hx)
  have hint : ∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, φ x • g x = 0 := by
    intro φ hφ hφc hφO
    have hφ1 : ∀ v, Continuous fun x => fderiv ℝ φ x v := fun v =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hzero : ∀ {h : ChartPlane → ℝ}, (∀ x ∉ tsupport φ, h x = 0) →
        ∫ x in O, h x = ∫ x, h x := fun h0 =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun h' => hx (hφO h')
    have hw := hweak φ hφ hφc hφO
    rw [hzero (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx])] at hw
    simp_rw [rb_toLp_eq_sum, map_sum, map_smul, smul_eq_mul] at hw
    have hIi (i : Fin 2) : Integrable (fun x => F x i * fderiv ℝ φ x (e i)) :=
      rb_integrable_of_tsupport hφc (((hFi i).mono hφO).mul (hφ1 _).continuousOn)
        fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
    rw [integral_finsetSum _ (fun i _ => hIi i)] at hw
    have hderφ (i : Fin 2) : ∀ x ∈ tsupport φ,
        fderiv ℝ (fun y => F y i) x (e i) = DF x (e i) i := fun x hx => by
      rw [(hcomp i x (hφO hx)).fderiv]
      rfl
    have hJi (i : Fin 2) : Integrable (fun x => φ x * DF x (e i) i) :=
      rb_integrable_of_tsupport hφc (hφ.continuous.continuousOn.mul ((hDFi i).mono hφO))
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    have hibp (i : Fin 2) : ∫ x, F x i * fderiv ℝ φ x (e i) = -∫ x, φ x * DF x (e i) i := by
      have hK1 : Integrable (fun x => fderiv ℝ (fun y => F y i) x (e i) * φ x) := by
        refine (hJi i).congr (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport φ
        · change φ x * DF x (e i) i = fderiv ℝ (fun y => F y i) x (e i) * φ x
          rw [hderφ i x hx, mul_comm]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have hK3 : Integrable (fun x => F x i * φ x) :=
        rb_integrable_of_tsupport hφc (((hFi i).mono hφO).mul hφ.continuous.continuousOn)
          fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
      rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hK1 (hIi i) hK3
        (fun x hx => (hcomp i x (hφO hx)).differentiableAt)
        (fun x _ => (hφ.differentiable (by simp)) x)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · change fderiv ℝ (fun y => F y i) x (e i) * φ x = φ x * DF x (e i) i
        rw [hderφ i x hx, mul_comm]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [hibp, Finset.sum_neg_distrib, neg_eq_zero] at hw
    simp_rw [smul_eq_mul, hgdef, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hJi i)]
    exact hw
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.locallyIntegrableOn hO.measurableSet) hint
  have heq : EqOn g 0 O := Measure.eqOn_open_of_ae_eq (μ := volume)
    (by rw [EventuallyEq, ae_restrict_iff' hO.measurableSet]; exact hae) hO hg continuousOn_const
  exact fun x hx => heq hx

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_uniqueDiffOn_rrClosedPatch
#print axioms PLaplaceGenus.rb_rrClosedPatch_subset_closure
#print axioms PLaplaceGenus.rb_hasFDerivWithinAt_of_chartDifferential
#print axioms PLaplaceGenus.rb_contDiffOn_succ_of_gradient
#print axioms PLaplaceGenus.rb_div_eq_zero_of_weak
