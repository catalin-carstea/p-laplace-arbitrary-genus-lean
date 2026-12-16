import ReconstructionBootstrapClassical

/-!
# Reconstruction, task 2: the mixed second derivative

`rb_mixed_partial` (ours, an instance of Peano's form of the symmetry of second derivatives):
if `u` is differentiable on an open set with gradient `v`, and the tangential component
`w = v · 1 = ∂₁u` is `C¹` there, then the normal component `v · 0 = ∂₀u` has a derivative in the
tangential direction, equal to `∂₀w`. This is the manuscript's tacit identity
`∂₁∂₂u = ∂₂∂₁u` behind "The tangential derivative of `P₂(q, ∂u)` is also Hölder continuous".

The proof: along tangential segments `u(x + t e₁) - u(x) = ∫₀ᵗ w(x + s e₁) ds`; differentiating
in the normal direction under the integral gives
`v(q + t e₁)₀ - v(q)₀ = ∫₀ᵗ ∂₀w(q + s e₁) ds`, and the fundamental theorem of calculus finishes.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology Interval

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem rb_norm_basis (i : Fin 2) : ‖e i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i

theorem rb_fderiv_basis_eq {u : ChartPlane → ℝ} {v : ChartPlane → Covector} {y : ChartPlane}
    (h : chartDifferential u y = v y) (i : Fin 2) : fderiv ℝ u y (e i) = v y i := by
  rw [← h]; rfl

theorem rb_abs_le_of_mem_uIcc {s t : ℝ} (hs : s ∈ [[(0 : ℝ), t]]) : |s| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at hs
    rw [abs_of_nonneg hs.1, abs_of_nonneg h]
    exact hs.2
  · rw [uIcc_of_ge h] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos h]
    linarith [hs.1]

/-- **Mixed partial derivatives** (Peano). -/
theorem rb_mixed_partial {O : Set ChartPlane} (hO : IsOpen O) {u : ChartPlane → ℝ}
    {v : ChartPlane → Covector}
    (hdu : ∀ q ∈ O, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    {Dw : ChartPlane → ChartPlane →L[ℝ] ℝ} (hw : ∀ q ∈ O, HasFDerivAt (fun x => v x 1) (Dw q) q)
    (hDw : ContinuousOn Dw O) :
    ∀ q ∈ O, HasLineDerivAt ℝ (fun x => v x 0) (Dw q (e 0)) q (e 1) := by
  intro q hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO q hq
  set δ := ε / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hcb : closedBall q (ε / 2) ⊆ O :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall q (ε / 2)).exists_bound_of_continuousOn
    (hDw.mono hcb)
  -- points `q + r e₀ + s e₁` with `|r|, |s| < δ` lie in the closed ball
  have hmem : ∀ r s : ℝ, |r| < δ → |s| ≤ δ → q + r • e 0 + s • e 1 ∈ closedBall q (ε / 2) := by
    intro r s hr hs
    rw [mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc ‖r • e 0 + s • e 1‖ ≤ ‖r • e 0‖ + ‖s • e 1‖ := norm_add_le _ _
      _ = |r| + |s| := by rw [norm_smul, norm_smul, rb_norm_basis, rb_norm_basis,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
      _ ≤ ε / 2 := by linarith
  have hwc : ContinuousOn (fun x => v x 1) O := fun x hx =>
    (hw x hx).continuousAt.continuousWithinAt
  -- (a) the fundamental theorem of calculus along tangential segments
  have hftc : ∀ r t : ℝ, |r| < δ → |t| ≤ δ →
      u (q + r • e 0 + t • e 1) - u (q + r • e 0) =
        ∫ s in (0 : ℝ)..t, v (q + r • e 0 + s • e 1) 1 := by
    intro r t hr ht
    have hs : ∀ s ∈ [[(0 : ℝ), t]], q + r • e 0 + s • e 1 ∈ O := fun s hs =>
      hcb (hmem r s hr ((rb_abs_le_of_mem_uIcc hs).trans ht))
    have hcont : ContinuousOn (fun s : ℝ => v (q + r • e 0 + s • e 1) 1) [[(0 : ℝ), t]] :=
      hwc.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun s hs' => hs s hs'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => u (q + r • e 0 + s • e 1))
      (fun s hs' => ?_) (hcont.intervalIntegrable)]
    · simp
    · have hline : HasDerivAt (fun s : ℝ => q + r • e 0 + s • e 1) (e 1) s := by
        simpa using ((hasDerivAt_id s).smul_const (e 1)).const_add (q + r • e 0)
      have := ((hdu _ (hs s hs')).1.hasFDerivAt).comp_hasDerivAt s hline
      rwa [rb_fderiv_basis_eq (hdu _ (hs s hs')).2] at this
  -- (b) differentiating in the normal direction under the integral
  have hnorm : ∀ r : ℝ, r ∈ ball (0 : ℝ) δ → |r| < δ := fun r hr => by
    simpa [Real.dist_eq] using hr
  have hdiff : ∀ t : ℝ, |t| ≤ δ →
      v (q + t • e 1) 0 - v q 0 = ∫ s in (0 : ℝ)..t, Dw (q + s • e 1) (e 0) := by
    intro t ht
    have hpt : ∀ r s : ℝ, |r| < δ → s ∈ Ι (0 : ℝ) t → q + r • e 0 + s • e 1 ∈ O :=
      fun r s hr hs => hcb (hmem r s hr
        ((rb_abs_le_of_mem_uIcc (uIoc_subset_uIcc hs)).trans ht))
    have hpt' : ∀ r s : ℝ, |r| < δ → s ∈ [[(0 : ℝ), t]] → q + r • e 0 + s • e 1 ∈ O :=
      fun r s hr hs => hcb (hmem r s hr ((rb_abs_le_of_mem_uIcc hs).trans ht))
    have hline (r s : ℝ) : Continuous fun s' : ℝ => q + r • e 0 + s' • e 1 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hFc : ∀ r : ℝ, |r| < δ →
        ContinuousOn (fun s : ℝ => v (q + r • e 0 + s • e 1) 1) [[(0 : ℝ), t]] :=
      fun r hr => hwc.comp (hline r 0).continuousOn fun s hs => hpt' r s hr hs
    have hF'c : ContinuousOn (fun s : ℝ => Dw (q + (0 : ℝ) • e 0 + s • e 1) (e 0))
        [[(0 : ℝ), t]] :=
      (hDw.comp (hline 0 0).continuousOn fun s hs => hpt' 0 s (by simpa using hδ) hs).clm_apply
        continuousOn_const
    have hI := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := t) (x₀ := (0 : ℝ)) (s := ball (0 : ℝ) δ)
      (bound := fun _ => M)
      (F := fun r s => v (q + r • e 0 + s • e 1) 1)
      (F' := fun r s => Dw (q + r • e 0 + s • e 1) (e 0)) (ball_mem_nhds 0 hδ)
      (by
        filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with r hr
        exact ((hFc r (hnorm r hr)).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hFc 0 (by simpa using hδ)).intervalIntegrable)
      ((hF'c.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun s hs r hr => by
        have hy := hmem r s (hnorm r hr)
          ((rb_abs_le_of_mem_uIcc (uIoc_subset_uIcc hs)).trans ht)
        calc ‖Dw (q + r • e 0 + s • e 1) (e 0)‖ ≤ ‖Dw (q + r • e 0 + s • e 1)‖ * ‖e 0‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M := by rw [rb_norm_basis, mul_one]; exact hM _ hy)
      intervalIntegrable_const
      (Eventually.of_forall fun s hs r hr => by
        have hl : HasDerivAt (fun r : ℝ => q + r • e 0 + s • e 1) (e 0) r := by
          simpa using (((hasDerivAt_id r).smul_const (e 0)).const_add q).add_const (s • e 1)
        exact (hw _ (hpt r s (hnorm r hr) hs)).comp_hasDerivAt r hl)
    have hΦ : HasDerivAt (fun r : ℝ => u (q + r • e 0 + t • e 1) - u (q + r • e 0))
        (v (q + t • e 1) 0 - v q 0) 0 := by
      have hl1 : HasDerivAt (fun r : ℝ => q + r • e 0 + t • e 1) (e 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).const_add q).add_const (t • e 1)
      have hl2 : HasDerivAt (fun r : ℝ => q + r • e 0) (e 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).const_add q
      have hq1 : q + (0 : ℝ) • e 0 + t • e 1 ∈ O := hpt' 0 t (by simpa using hδ) right_mem_uIcc
      have hq2 : q + (0 : ℝ) • e 0 ∈ O := by simpa using hq
      have h1 := ((hdu _ hq1).1.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl1
      have h2 := ((hdu _ hq2).1.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl2
      rw [rb_fderiv_basis_eq (hdu _ hq1).2] at h1
      rw [rb_fderiv_basis_eq (hdu _ hq2).2] at h2
      convert h1.sub h2 using 1
      · funext r; rfl
      · simp
    have heq : (fun r : ℝ => u (q + r • e 0 + t • e 1) - u (q + r • e 0)) =ᶠ[𝓝 0]
        fun r => ∫ s in (0 : ℝ)..t, v (q + r • e 0 + s • e 1) 1 := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with r hr
      exact hftc r t (hnorm r hr) ht
    have := hΦ.unique (hI.2.congr_of_eventuallyEq heq)
    simpa using this
  -- (c) the fundamental theorem of calculus at `t = 0`
  have hgc : ContinuousOn (fun s : ℝ => Dw (q + s • e 1) (e 0)) (Ioo (-δ) δ) := by
    refine (hDw.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun s hs => ?_).clm_apply continuousOn_const
    have := hmem 0 s (by simpa using hδ) (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
    exact hcb (by simpa using this)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hderiv := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (f := fun s : ℝ => Dw (q + s • e 1) (e 0)) (by simp)
    (hgc.stronglyMeasurableAtFilter isOpen_Ioo 0 h0)
    (hgc.continuousAt (isOpen_Ioo.mem_nhds h0))
  have hfin := (hderiv.const_add (v q 0)).congr_of_eventuallyEq (f₁ := fun t => v (q + t • e 1) 0)
    (by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
      have := hdiff t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
      linarith)
  simpa [HasLineDerivAt] using hfin

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_mixed_partial
