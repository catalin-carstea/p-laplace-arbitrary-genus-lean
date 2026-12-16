import ReconstructionRegularityQuasilinear

/-!
# Reconstruction, task 2: the difference-quotient equation

The first step of the noncritical upgrade in the proof of `prop:reg`
(`inbox/p_Laplace_arbitrary_genus.tex`, lines 621–643): for a step `h ≠ 0` in a direction `e`,
the difference quotient `v_h(q) = (u(q + h e) - u(q)) / h` of a `C¹` weak solution of
`div P(q, ∂u) = 0` solves the linear divergence-form equation

`∂ᵢ(B_hⁱʲ ∂ⱼ v_h + F_hⁱ) = 0`

weakly, with coefficients obtained by integrating the derivative of `P` along a segment.
This is the ingredient of `ReconstructionQuasilinearChartRegularityPremise` that does not
depend on any estimate. It is proved here for an abstract flux `P` which is `C¹` on an open set
`W` of pairs `(q, ξ)` containing the segments used.

The segment is the straight path `γ(t) = (q + t h e, (1 - t) ∂u(q) + t ∂u(q + h e))` in the
product space, so that

* `B_h(q) = ∫₀¹ D_ξ P(γ(t)) dt` and `F_h(q) = ∫₀¹ D_q P(γ(t))[e] dt`,

which differ from the manuscript's two-segment formulas only in the choice of path; the
manuscript's ellipticity remark ("the gradients lie in a closed ball disjoint from the origin.
This ball can be chosen convex. Thus `D_ξ P` is uniformly elliptic on all the line segments
used below") applies to this path verbatim.

* `rr_flux_sub_eq_integral` : `P(q + h e, ξ₁) - P(q, ξ₀) = B (ξ₁ - ξ₀) + h F` along the path.
* `rr_differenceQuotient_weak` : the weak equation of `v_h` against every smooth compactly
  supported test whose support and its translate by `h e` lie in the patch.

The remaining steps of the noncritical upgrade (uniform `C^{0,β}` bounds on `B_h`, `F_h`; the
boundary and interior Schauder estimates for divergence-form equations; the limit `h → 0`; the
normal derivative from the flux component `P₂` and the implicit function theorem; the Schauder
bootstrap of the classical equation) are not formalized here.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace Metric
open scoped Manifold ENNReal NNReal ContDiff Topology Interval

namespace PLaplaceGenus

/-- The straight path from `(q, ξ₀)` to `(q + h e, ξ₁)` in the product of the chart plane and
the covectors. -/
def rrPath (q e : ChartPlane) (h : ℝ) (ξ₀ ξ₁ : Covector) (t : ℝ) : ChartPlane × Covector :=
  (q + (t * h) • e, (1 - t) • ξ₀ + t • ξ₁)

/-- The integrated `ξ`-derivative of the flux along the path. -/
def rrPathB (P : ChartPlane → Covector → Covector) (q e : ChartPlane) (h : ℝ)
    (ξ₀ ξ₁ : Covector) : Covector →L[ℝ] Covector :=
  ∫ t in (0 : ℝ)..1, (fderiv ℝ (fun z : ChartPlane × Covector => P z.1 z.2)
    (rrPath q e h ξ₀ ξ₁ t)).comp (ContinuousLinearMap.inr ℝ ChartPlane Covector)

/-- The integrated `q`-derivative of the flux in the direction `e` along the path. -/
def rrPathF (P : ChartPlane → Covector → Covector) (q e : ChartPlane) (h : ℝ)
    (ξ₀ ξ₁ : Covector) : Covector :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun z : ChartPlane × Covector => P z.1 z.2)
    (rrPath q e h ξ₀ ξ₁ t) (e, 0)

theorem continuous_rrPath (q e : ChartPlane) (h : ℝ) (ξ₀ ξ₁ : Covector) :
    Continuous (rrPath q e h ξ₀ ξ₁) := by
  unfold rrPath
  fun_prop

theorem hasDerivAt_rrPath (q e : ChartPlane) (h : ℝ) (ξ₀ ξ₁ : Covector) (t : ℝ) :
    HasDerivAt (rrPath q e h ξ₀ ξ₁) (h • e, ξ₁ - ξ₀) t := by
  unfold rrPath
  refine HasDerivAt.prodMk ?_ ?_
  · have h1 : HasDerivAt (fun s : ℝ => s * h) h t := by
      simpa using (hasDerivAt_id t).mul_const h
    simpa using (h1.smul_const e).const_add q
  · have h1 : HasDerivAt (fun s : ℝ => (1 - s) • ξ₀) ((-1 : ℝ) • ξ₀) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).smul_const ξ₀
    have h2 : HasDerivAt (fun s : ℝ => s • ξ₁) ((1 : ℝ) • ξ₁) t :=
      (hasDerivAt_id t).smul_const ξ₁
    convert h1.add h2 using 1
    simp [sub_eq_add_neg, add_comm]

/-- **The mean value formula along the path.** If the flux is `C¹` on an open set containing the
path, then `P(q + h e, ξ₁) - P(q, ξ₀) = B (ξ₁ - ξ₀) + h F`. -/
theorem rr_flux_sub_eq_integral {P : ChartPlane → Covector → Covector}
    {W : Set (ChartPlane × Covector)} (hW : IsOpen W)
    (hP : ContDiffOn ℝ 1 (fun z : ChartPlane × Covector => P z.1 z.2) W)
    (q e : ChartPlane) (h : ℝ) (ξ₀ ξ₁ : Covector)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, rrPath q e h ξ₀ ξ₁ t ∈ W) :
    P (q + h • e) ξ₁ - P q ξ₀ =
      rrPathB P q e h ξ₀ ξ₁ (ξ₁ - ξ₀) + h • rrPathF P q e h ξ₀ ξ₁ := by
  set P' : ChartPlane × Covector → Covector := fun z => P z.1 z.2 with hP'
  set D := fderiv ℝ P' with hD
  have hDc : ContinuousOn (fun t => D (rrPath q e h ξ₀ ξ₁ t)) (Icc 0 1) :=
    (hP.continuousOn_fderiv_of_isOpen hW le_rfl).comp (continuous_rrPath q e h ξ₀ ξ₁).continuousOn
      hpath
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => P' (rrPath q e h ξ₀ ξ₁ s))
      (D (rrPath q e h ξ₀ ξ₁ t) (h • e, ξ₁ - ξ₀)) t := by
    intro t ht
    rw [hIcc] at ht
    have hdiff : DifferentiableAt ℝ P' (rrPath q e h ξ₀ ξ₁ t) :=
      (hP.differentiableOn one_ne_zero _ (hpath t ht)).differentiableAt
        (hW.mem_nhds (hpath t ht))
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rrPath q e h ξ₀ ξ₁ t)
  have hint : IntervalIntegrable (fun t => D (rrPath q e h ξ₀ ξ₁ t)) volume 0 1 :=
    (hDc.mono (by rw [hIcc])).intervalIntegrable
  have hintB : IntervalIntegrable (fun t => (D (rrPath q e h ξ₀ ξ₁ t)).comp
      (ContinuousLinearMap.inr ℝ ChartPlane Covector)) volume 0 1 := by
    have hc : ContinuousOn (fun t => (D (rrPath q e h ξ₀ ξ₁ t)).comp
        (ContinuousLinearMap.inr ℝ ChartPlane Covector)) (uIcc 0 1) := by
      rw [hIcc]
      exact hDc.clm_comp continuousOn_const
    exact hc.intervalIntegrable
  have hint' : IntervalIntegrable (fun t => D (rrPath q e h ξ₀ ξ₁ t) (h • e, ξ₁ - ξ₀))
      volume 0 1 := by
    have hc : ContinuousOn (fun t => D (rrPath q e h ξ₀ ξ₁ t) (h • e, ξ₁ - ξ₀)) (uIcc 0 1) := by
      rw [hIcc]
      exact hDc.clm_apply continuousOn_const
    exact hc.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint'
  have h1 : rrPath q e h ξ₀ ξ₁ 1 = (q + h • e, ξ₁) := by simp [rrPath]
  have h0 : rrPath q e h ξ₀ ξ₁ 0 = (q, ξ₀) := by simp [rrPath]
  simp only [P', h1, h0] at hFTC
  rw [← hFTC]
  have hsplit : ∀ t, D (rrPath q e h ξ₀ ξ₁ t) (h • e, ξ₁ - ξ₀) =
      (D (rrPath q e h ξ₀ ξ₁ t)).comp (ContinuousLinearMap.inr ℝ ChartPlane Covector)
        (ξ₁ - ξ₀) + h • D (rrPath q e h ξ₀ ξ₁ t) (e, 0) := by
    intro t
    have : ((h • e, ξ₁ - ξ₀) : ChartPlane × Covector) = (0, ξ₁ - ξ₀) + h • (e, 0) := by
      ext <;> simp
    rw [this, map_add, map_smul]
    rfl
  simp_rw [hsplit]
  have hintF : IntervalIntegrable (fun t => D (rrPath q e h ξ₀ ξ₁ t) (e, 0)) volume 0 1 := by
    have hc : ContinuousOn (fun t => D (rrPath q e h ξ₀ ξ₁ t) (e, 0)) (uIcc 0 1) := by
      rw [hIcc]
      exact hDc.clm_apply continuousOn_const
    exact hc.intervalIntegrable
  have hintBv : IntervalIntegrable (fun t => (D (rrPath q e h ξ₀ ξ₁ t)).comp
      (ContinuousLinearMap.inr ℝ ChartPlane Covector) (ξ₁ - ξ₀)) volume 0 1 := by
    have hc : ContinuousOn (fun t => (D (rrPath q e h ξ₀ ξ₁ t)).comp
        (ContinuousLinearMap.inr ℝ ChartPlane Covector) (ξ₁ - ξ₀)) (uIcc 0 1) := by
      rw [hIcc]
      exact (hDc.clm_comp continuousOn_const).clm_apply continuousOn_const
    exact hc.intervalIntegrable
  have hintF' : IntervalIntegrable (fun t => h • D (rrPath q e h ξ₀ ξ₁ t) (e, 0)) volume 0 1 :=
    hintF.smul h
  rw [intervalIntegral.integral_add hintBv hintF', intervalIntegral.integral_smul,
    ← ContinuousLinearMap.intervalIntegral_apply hintB]
  rfl

/-- The difference quotient `v_h(q) = (u(q + h e) - u(q)) / h`. -/
def rrDiffQuot (u : ChartPlane → ℝ) (e : ChartPlane) (h : ℝ) (q : ChartPlane) : ℝ :=
  h⁻¹ * (u (q + h • e) - u q)

/-- The gradient of the difference quotient is the difference quotient of the gradient. -/
theorem rr_diffQuot_chartDifferential {u : ChartPlane → ℝ} {v : ChartPlane → Covector}
    {O : Set ChartPlane} (hu : ∀ q ∈ O, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (e : ChartPlane) (h : ℝ) {q : ChartPlane} (hq : q ∈ O) (hqe : q + h • e ∈ O) :
    DifferentiableAt ℝ (rrDiffQuot u e h) q ∧
      chartDifferential (rrDiffQuot u e h) q = h⁻¹ • (v (q + h • e) - v q) := by
  have h1 : HasFDerivAt (fun x => u (x + h • e)) (fderiv ℝ u (q + h • e)) q :=
    (hasFDerivAt_comp_add_right (h • e)).2 (hu _ hqe).1.hasFDerivAt
  have hfull : HasFDerivAt (rrDiffQuot u e h)
      (h⁻¹ • (fderiv ℝ u (q + h • e) - fderiv ℝ u q)) q :=
    (h1.sub (hu q hq).1.hasFDerivAt).const_mul h⁻¹
  refine ⟨hfull.differentiableAt, ?_⟩
  funext i
  have hv1 := congrFun (hu _ hqe).2 i
  have hv0 := congrFun (hu q hq).2 i
  simp only [chartDifferential] at hv1 hv0 ⊢
  rw [hfull.fderiv]
  change h⁻¹ * ((fderiv ℝ u (q + h • e)) _ - (fderiv ℝ u q) _) = h⁻¹ * (v (q + h • e) i - v q i)
  rw [hv1, hv0]

/-- A smooth compactly supported test paired with a field continuous on its support is
integrable. -/
theorem rr_integrable_fderiv_apply {φ : ChartPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {J : ChartPlane → ChartPlane}
    (hJ : ContinuousOn J (tsupport φ)) :
    Integrable (fun q => fderiv ℝ φ q (J q)) := by
  have hcont : ContinuousOn (fun q => fderiv ℝ φ q (J q)) (tsupport φ) :=
    (hφ.continuous_fderiv (by simp)).continuousOn.clm_apply hJ
  have hint := hcont.integrableOn_compact (μ := volume) hφc
  refine (integrableOn_iff_integrable_of_support_subset fun q hq => ?_).1 hint
  by_contra hns
  exact hq (by simp [fderiv_of_notMem_tsupport ℝ hns])

set_option maxHeartbeats 1000000 in
/-- **The difference-quotient equation.** Let the flux `P` be `C¹` on an open set `W`, let `u` be
differentiable on the open patch `O` with gradient `v` continuous on `O`, and let `P(q, v(q))` be
weakly divergence free against compactly supported smooth tests in `O`. For `h ≠ 0`, a direction
`e` and a test `φ` whose support and its translate by `h e` lie in `O`, with the paths
`rrPath q e h (v q) (v (q + h e))` in `W`, the difference quotient `v_h` is differentiable on the
support of `φ` with gradient `(v(q + h e) - v(q)) / h`, and

`∫_O ⟨∇φ, B_h ∇v_h + F_h⟩ = 0`. -/
theorem rr_differenceQuotient_weak {P : ChartPlane → Covector → Covector}
    {W : Set (ChartPlane × Covector)} (hW : IsOpen W)
    (hP : ContDiffOn ℝ 1 (fun z : ChartPlane × Covector => P z.1 z.2) W)
    {O : Set ChartPlane} {u : ChartPlane → ℝ} {v : ChartPlane → Covector}
    (hu : ∀ q ∈ O, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : ContinuousOn v O)
    (hweak : ∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ q in O, fderiv ℝ φ q (WithLp.toLp 2 (P q (v q)))) = 0)
    (e : ChartPlane) {h : ℝ} (hh : h ≠ 0)
    (φ : ChartPlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) (hφh : ∀ q ∈ tsupport φ, q + h • e ∈ O)
    (hpath : ∀ q ∈ tsupport φ, ∀ t ∈ Icc (0 : ℝ) 1,
      rrPath q e h (v q) (v (q + h • e)) t ∈ W) :
    (∀ q ∈ tsupport φ, DifferentiableAt ℝ (rrDiffQuot u e h) q ∧
      chartDifferential (rrDiffQuot u e h) q = h⁻¹ • (v (q + h • e) - v q)) ∧
    (∫ q in O, fderiv ℝ φ q (WithLp.toLp 2
      (rrPathB P q e h (v q) (v (q + h • e)) (chartDifferential (rrDiffQuot u e h) q) +
        rrPathF P q e h (v q) (v (q + h • e))))) = 0 := by
  have hdq : ∀ q ∈ tsupport φ, DifferentiableAt ℝ (rrDiffQuot u e h) q ∧
      chartDifferential (rrDiffQuot u e h) q = h⁻¹ • (v (q + h • e) - v q) :=
    fun q hq => rr_diffQuot_chartDifferential hu e h (hφO hq) (hφh q hq)
  refine ⟨hdq, ?_⟩
  set A : ChartPlane → ℝ := fun q => fderiv ℝ φ q (WithLp.toLp 2 (P (q + h • e) (v (q + h • e))))
    with hA
  set C : ChartPlane → ℝ := fun q => fderiv ℝ φ q (WithLp.toLp 2 (P q (v q))) with hC
  -- pointwise identity
  have hpt : ∀ q, fderiv ℝ φ q (WithLp.toLp 2
      (rrPathB P q e h (v q) (v (q + h • e)) (chartDifferential (rrDiffQuot u e h) q) +
        rrPathF P q e h (v q) (v (q + h • e)))) = h⁻¹ * (A q - C q) := by
    intro q
    by_cases hq : q ∈ tsupport φ
    · rw [(hdq q hq).2, map_smul]
      have hmv := rr_flux_sub_eq_integral hW hP q e h (v q) (v (q + h • e)) (hpath q hq)
      have hlin : h⁻¹ • rrPathB P q e h (v q) (v (q + h • e)) (v (q + h • e) - v q) +
          rrPathF P q e h (v q) (v (q + h • e)) =
          h⁻¹ • (P (q + h • e) (v (q + h • e)) - P q (v q)) := by
        rw [hmv, smul_add, smul_smul, inv_mul_cancel₀ hh, one_smul]
      rw [hlin, WithLp.toLp_smul, WithLp.toLp_sub, map_smul, map_sub, smul_eq_mul]
    · simp [hA, hC, fderiv_of_notMem_tsupport ℝ hq]
  have hoff : ∀ {f : ChartPlane → ℝ}, (∀ q, q ∉ tsupport φ → f q = 0) →
      (∫ q in O, f q) = ∫ q, f q := fun hf =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => hf q fun h' => hq (hφO h')
  rw [hoff (fun q hq => by rw [hpt q]; simp [hA, hC, fderiv_of_notMem_tsupport ℝ hq])]
  simp_rw [hpt]
  -- integrability
  have hPc : ContinuousOn (fun z : ChartPlane × Covector => P z.1 z.2) W := hP.continuousOn
  have hCi : Integrable C := by
    refine rr_integrable_fderiv_apply hφ hφc ?_
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (hPc.comp
      (continuousOn_id.prodMk (hv.mono hφO)) fun q hq => ?_)
    simpa [rrPath] using hpath q hq 0 ⟨le_rfl, zero_le_one⟩
  have hAi : Integrable A := by
    refine rr_integrable_fderiv_apply hφ hφc ?_
    have hshift : ContinuousOn (fun q => v (q + h • e)) (tsupport φ) :=
      hv.comp (continuous_id.add continuous_const : Continuous fun q : ChartPlane => q + h • e).continuousOn fun q hq => hφh q hq
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (hPc.comp
      ((continuous_id.add continuous_const : Continuous fun q : ChartPlane => q + h • e).continuousOn.prodMk hshift) fun q hq => ?_)
    simpa [rrPath] using hpath q hq 1 ⟨zero_le_one, le_rfl⟩
  rw [integral_const_mul, integral_sub hAi hCi]
  -- the two integrals vanish
  have hCz : (∫ q, C q) = 0 := by
    rw [← hoff (fun q hq => by simp [hC, fderiv_of_notMem_tsupport ℝ hq])]
    exact hweak φ hφ hφc hφO
  set ψ : ChartPlane → ℝ := fun x => φ (x + -(h • e)) with hψ
  have hψs : tsupport ψ ⊆ O := by
    intro x hx
    have hx' : x ∈ (Homeomorph.addRight (-(h • e))) ⁻¹' tsupport φ := by
      rwa [← tsupport_comp_eq_preimage]
    simpa using hφh _ hx'
  have hψd : ∀ x, fderiv ℝ ψ x = fderiv ℝ φ (x + -(h • e)) := fun x =>
    fderiv_comp_add_right (-(h • e))
  have hAz : (∫ q, A q) = 0 := by
    rw [← integral_add_right_eq_self A (-(h • e))]
    have hAeq : (fun x => A (x + -(h • e))) =
        fun x => fderiv ℝ ψ x (WithLp.toLp 2 (P x (v x))) := by
      funext x
      simp [hA, hψd]
    rw [hAeq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ fun h' => hx (hψs h')])]
    exact hweak ψ (hφ.comp (contDiff_id.add contDiff_const))
      (hφc.comp_homeomorph (Homeomorph.addRight (-(h • e)))) hψs
  rw [hAz, hCz, sub_zero, mul_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.rr_flux_sub_eq_integral
#print axioms PLaplaceGenus.rr_diffQuot_chartDifferential
#print axioms PLaplaceGenus.rr_differenceQuotient_weak
