import ReconstructionGradientHolderInterior

/-!
# The face normal step from the Hölder continuity of the normal flux component

Manuscript (proof of `prop:reg`): "Since `∂_{ξ₂}P₂` has a strictly positive lower bound, the
implicit function theorem expresses `∂₂u` … in terms of `q`, `∂₁u` and `P₂(q, ∂u)`." At the
`C^α` level this needs no implicit function theorem: on a patch where the gradient stays in a
small closed ball `B̄(v q₀, ρ) ⊆ U`, the normal component `ξ₀ ↦ P(q, ξ)₀` is uniformly increasing
(`∂_{ξ₀}P₀ ≥ λ > 0`), so

`λ |v x 0 - v y 0| ≤ |P(x, v x)₀ - P(y, v y)₀| + L (|x - y| + |v x 1 - v y 1|)`

(`rgh_normal_of_flux`). Hence the face normal step `ReconstructionFaceNormalHolderStep` follows from
`ReconstructionFaceFluxHolderStep`: at a face centre, if `∂₁u` is Hölder, then the normal flux
component `P(q, ∂u)₀` is Hölder (the manuscript's "Hence this flux component is `C^{…}` up to the
flat face"). The normal coordinate is `q 0`.
-/

noncomputable section

open Set Filter Metric MeasureTheory Matrix
open scoped NNReal ContDiff Topology Interval

namespace PLaplaceGenus

/-- **Face flux Hölder step** (ours, application-specific): at a face centre, if the tangential
derivative `∂₁u` is Hölder on the patch, the normal flux component `P(q, v q)₀` is Hölder on a
smaller closed patch. -/
def ReconstructionFaceFluxHolderStep : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) (γ Kt : ℝ≥0),
    RGHData P U u ψ v q₀ r → q₀ 0 = 0 → 0 < γ →
    HolderOnWith Kt γ (fun q => v q 1) (rrClosedPatch q₀ r) →
    ∃ r' : ℝ, ∃ β K : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < β ∧
      HolderOnWith K β (fun q => P q (v q) 0) (rrClosedPatch q₀ r')

/-- **The normal derivative from the normal flux component** (no premise): if `∂₁u` and
`P(q, ∂u)₀` are Hölder on the patch, the whole gradient is Hölder on a smaller patch. -/
theorem rgh_normal_of_flux {P : ChartPlane → Covector → Covector} {U : Set Covector}
    {u ψ : ChartPlane → ℝ} {v : ChartPlane → Covector} {q₀ : ChartPlane} {r : ℝ}
    (d : RGHData P U u ψ v q₀ r) {γ Kt βf Kf : ℝ≥0} (hγ : 0 < γ) (hβf : 0 < βf)
    (h₁ : HolderOnWith Kt γ (fun q => v q 1) (rrClosedPatch q₀ r))
    (hH : HolderOnWith Kf βf (fun q => P q (v q) 0) (rrClosedPatch q₀ r)) :
    ∃ r' : ℝ, ∃ β K : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < β ∧
      HolderOnWith K β v (rrClosedPatch q₀ r') := by
  have hq₀K : q₀ ∈ rrClosedPatch q₀ r := ⟨mem_closedBall_self d.hr.le, d.hq₀⟩
  -- Step 1: the patch, the compact set `T` and the flux derivative.
  set ξ₀ := v q₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 d.hU ξ₀ (d.hvU q₀ hq₀K)
  set ρ := ε / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρε : ρ < ε := by rw [hρdef]; linarith
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousWithinAt_iff.1
    (d.hvc q₀ hq₀K) ρ hρ
  set r₁ := min (δ / 2) r with hr₁def
  have hr₁ : 0 < r₁ := lt_min (by positivity) d.hr
  have hr₁r : r₁ ≤ r := min_le_right _ _
  set K₁ := rrClosedPatch q₀ r₁
  have hK₁K : K₁ ⊆ rrClosedPatch q₀ r := rrClosedPatch_mono q₀ hr₁r
  have hq₀K₁ : q₀ ∈ K₁ := ⟨mem_closedBall_self hr₁.le, d.hq₀⟩
  have hvball : ∀ q ∈ K₁, v q ∈ ball ξ₀ ρ := fun q hq =>
    hδv (hK₁K hq) (lt_of_le_of_lt hq.1 (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  set T : Set (ChartPlane × Covector) := K₁ ×ˢ closedBall ξ₀ ρ
  have hU₁ : UniqueDiffOn ℝ K₁ := rb_uniqueDiffOn_rrClosedPatch d.hq₀ hr₁
  have hK₁c := rb_convex_rrClosedPatch q₀ r₁
  have hK₁k := rb_isCompact_rrClosedPatch q₀ r₁
  have hTc : Convex ℝ T := hK₁c.prod (convex_closedBall ξ₀ ρ)
  have hTk : IsCompact T := hK₁k.prod (isCompact_closedBall ξ₀ ρ)
  have hTu : UniqueDiffOn ℝ T := hU₁.prod (uniqueDiffOn_convex (convex_closedBall ξ₀ ρ)
    ⟨ξ₀, ball_subset_interior_closedBall (mem_ball_self hρ)⟩)
  set Pt : ChartPlane × Covector → Covector := fun z => P z.1 z.2 with hPtdef
  have hρU : closedBall ξ₀ ρ ⊆ U := (closedBall_subset_ball hρε).trans hεU
  have hPT : ContDiffOn ℝ ∞ Pt T := d.hP.mono (prod_mono hK₁K hρU)
  set DP := fderivWithin ℝ Pt T
  have hDP : ContDiffOn ℝ ∞ DP T := hPT.fderivWithin hTu (by simp)
  have hvc : ContinuousOn v (rrClosedPatch q₀ r) := d.hvc
  -- the `ξ`-part of `DP` is the derivative of `P q`
  have hPξ : ∀ q ∈ K₁, ∀ ξ ∈ closedBall ξ₀ ρ,
      HasFDerivAt (P q) ((DP (q, ξ)).comp (ContinuousLinearMap.inr ℝ ChartPlane Covector)) ξ := by
    intro q hq ξ hξ
    set T' : Set (ChartPlane × Covector) := K₁ ×ˢ ball ξ₀ ε
    have hT' : ContDiffOn ℝ ∞ Pt T' := d.hP.mono (prod_mono hK₁K hεU)
    have hξ' : ξ ∈ ball ξ₀ ε := closedBall_subset_ball hρε hξ
    have h := (hT'.differentiableOn (by simp) (q, ξ) ⟨hq, hξ'⟩).hasFDerivWithinAt
    have hTT : T ⊆ T' := prod_mono subset_rfl (closedBall_subset_ball hρε)
    have heq : DP (q, ξ) = fderivWithin ℝ Pt T' (q, ξ) :=
      (h.mono hTT).fderivWithin (hTu _ ⟨hq, hξ⟩)
    have h2 : HasFDerivWithinAt (fun ξ' => Pt (q, ξ'))
        ((fderivWithin ℝ Pt T' (q, ξ)).comp (ContinuousLinearMap.inr ℝ ChartPlane Covector))
        (ball ξ₀ ε) ξ :=
      h.comp ξ (hasFDerivAt_prodMk_right q ξ).hasFDerivWithinAt fun ξ' hξ' => ⟨hq, hξ'⟩
    rw [heq]
    exact h2.hasFDerivAt (isOpen_ball.mem_nhds hξ')
  -- coercivity
  set Q : ChartPlane × Covector → Covector →L[ℝ] Covector := fun z =>
    (DP z).comp (ContinuousLinearMap.inr ℝ ChartPlane Covector)
  have hQc : ContinuousOn Q T := hDP.continuousOn.clm_comp continuousOn_const
  obtain ⟨lam, hlam, hcoer⟩ := rb_exists_coercive hTk ⟨(q₀, ξ₀), hq₀K₁,
    mem_closedBall_self hρ.le⟩ hQc fun z hz η hη => by
      have h := d.hPpos z.1 (hK₁K hz.1) z.2 (hρU hz.2) η hη
      rw [(hPξ z.1 hz.1 z.2 hz.2).fderiv] at h
      exact h
  -- the Lipschitz bound of the flux on `T`
  obtain ⟨LP, hLP⟩ := hPT.exists_lipschitzOnWith (by simp) hTc hTk
  set e₀c : Covector := Pi.single 0 1 with he₀cdef
  have he₀n : ‖e₀c‖ = 1 := by simp [e₀c, Pi.norm_single]
  -- monotonicity in the normal covector component
  have hmono : ∀ x ∈ K₁, ∀ ξ : Covector, ∀ s : ℝ, 0 ≤ s → ξ ∈ closedBall ξ₀ ρ →
      ξ + s • e₀c ∈ closedBall ξ₀ ρ → lam * s ≤ P x (ξ + s • e₀c) 0 - P x ξ 0 := by
    intro x hx ξ s hs hξ hξs
    have hseg : ∀ t ∈ Icc (0 : ℝ) s, ξ + t • e₀c ∈ closedBall ξ₀ ρ := by
      intro t ht
      rcases hs.eq_or_lt with h0 | hpos
      · have ht0 : t = 0 := by linarith [ht.1, ht.2]
        rw [ht0, zero_smul, add_zero]
        exact hξ
      · have hc := (convex_closedBall ξ₀ ρ) hξ hξs (a := 1 - t / s) (b := t / s)
          (by rw [sub_nonneg, div_le_one hpos]; exact ht.2) (div_nonneg ht.1 hs) (by ring)
        have heq : (1 - t / s) • ξ + (t / s) • (ξ + s • e₀c) = ξ + t • e₀c := by
          rw [smul_add, smul_smul, div_mul_cancel₀ t hpos.ne', ← add_assoc, ← add_smul]
          congr 1
          rw [sub_add_cancel, one_smul]
        rw [← heq]
        exact hc
    have hder : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt (fun t => P x (ξ + t • e₀c) 0)
        ((Q (x, ξ + t • e₀c) e₀c) 0) t := by
      intro t ht
      have h1 := hPξ x hx _ (hseg t ht)
      have hl : HasDerivAt (fun t : ℝ => ξ + t • e₀c) e₀c t := by
        simpa using ((hasDerivAt_id t).smul_const e₀c).const_add ξ
      have h2 := h1.comp_hasDerivAt t hl
      exact hasDerivAt_pi.1 h2 0
    have hcont : ContinuousOn (fun t => P x (ξ + t • e₀c) 0) (Icc 0 s) := fun t ht =>
      (hder t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t => P x (ξ + t • e₀c) 0) (interior (Icc 0 s)) :=
      fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hge : ∀ t ∈ interior (Icc (0 : ℝ) s), lam ≤ deriv (fun t => P x (ξ + t • e₀c) 0) t := by
      intro t ht
      have ht' := interior_subset ht
      rw [(hder t ht').deriv]
      have hc := hcoer (x, ξ + t • e₀c) ⟨hx, hseg t ht'⟩ e₀c
      rw [he₀n, dotProduct_single, mul_one] at hc
      simpa using hc
    have := (convex_Icc (0 : ℝ) s).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge 0
      ⟨le_rfl, hs⟩ s ⟨hs, le_rfl⟩ hs
    simpa using this
  -- the key inequality
  have hkey : ∀ x ∈ K₁, ∀ y ∈ K₁, v y 0 ≤ v x 0 →
      lam * (v x 0 - v y 0) ≤ |P x (v x) 0 - P y (v y) 0| + LP * (dist x y + |v x 1 - v y 1|) := by
    intro x hx y hy hle
    set ξ' : Covector := v x - (v x 0 - v y 0) • e₀c with hξ'def
    have hξ'0 : ξ' 0 = v y 0 := by simp [ξ', e₀c]
    have hξ'1 : ξ' 1 = v x 1 := by simp [ξ', e₀c]
    have hvx := hvball x hx
    have hvy := hvball y hy
    have hξ'b : ξ' ∈ closedBall ξ₀ ρ := by
      rw [mem_closedBall, dist_pi_le_iff hρ.le]
      intro i
      fin_cases i
      · show dist (ξ' 0) (ξ₀ 0) ≤ ρ
        rw [hξ'0]
        exact (dist_le_pi_dist (v y) ξ₀ 0).trans (mem_ball.1 hvy).le
      · show dist (ξ' 1) (ξ₀ 1) ≤ ρ
        rw [hξ'1]
        exact (dist_le_pi_dist (v x) ξ₀ 1).trans (mem_ball.1 hvx).le
    have hsum : ξ' + (v x 0 - v y 0) • e₀c = v x := by simp [ξ']
    have h1 := hmono x hx ξ' _ (sub_nonneg.2 hle) hξ'b
      (by rw [hsum]; exact ball_subset_closedBall hvx)
    rw [hsum] at h1
    have h2 : |P x ξ' 0 - P y (v y) 0| ≤ LP * (dist x y + |v x 1 - v y 1|) := by
      have hL := hLP.dist_le_mul (x, ξ') ⟨hx, hξ'b⟩ (y, v y) ⟨hy, ball_subset_closedBall hvy⟩
      have hc : |P x ξ' 0 - P y (v y) 0| ≤ dist (P x ξ') (P y (v y)) := by
        rw [← Real.dist_eq]
        exact dist_le_pi_dist _ _ 0
      have hd : dist (x, ξ') (y, v y) ≤ dist x y + |v x 1 - v y 1| := by
        rw [Prod.dist_eq]
        refine max_le (le_add_of_nonneg_right (abs_nonneg _)) ?_
        refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
        fin_cases i
        · show dist (ξ' 0) (v y 0) ≤ _
          rw [hξ'0, dist_self]
          positivity
        · show dist (ξ' 1) (v y 1) ≤ _
          rw [hξ'1, Real.dist_eq]
          linarith [dist_nonneg (x := x) (y := y)]
      calc |P x ξ' 0 - P y (v y) 0| ≤ dist (P x ξ') (P y (v y)) := hc
        _ ≤ LP * dist (x, ξ') (y, v y) := hL
        _ ≤ LP * (dist x y + |v x 1 - v y 1|) := by gcongr
    linarith [le_abs_self (P x (v x) 0 - P y (v y) 0),
      neg_abs_le (P x ξ' 0 - P y (v y) 0)]
  -- Hölder bounds with a common exponent
  set θ : ℝ≥0 := min βf (min γ 1)
  have hθ : 0 < θ := lt_min hβf (lt_min hγ one_pos)
  have hD₁ := rb_dist_le_rrClosedPatch (q₀ := q₀) hr₁
  have hDe : ∀ x ∈ K₁, ∀ y ∈ K₁, edist x y ≤ ((2 * r₁).toNNReal : ℝ≥0) := fun x hx y hy => by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hD₁ x hx y hy)
  have hH' := (hH.mono hK₁K).of_le hDe (min_le_left _ _ : θ ≤ βf)
  have ha' := (h₁.mono hK₁K).of_le hDe ((min_le_right _ _).trans (min_le_left _ _) : θ ≤ γ)
  have hid : HolderOnWith 1 1 (fun q : ChartPlane => q) K₁ :=
    (LipschitzWith.id.lipschitzOnWith (s := K₁)).holderOnWith
  have hid' := hid.of_le hDe ((min_le_right _ _).trans (min_le_right _ _) : θ ≤ 1)
  set CH := Kf * ((2 * r₁).toNNReal : ℝ≥0) ^ ((βf : ℝ) - θ)
  set Ca := Kt * ((2 * r₁).toNNReal : ℝ≥0) ^ ((γ : ℝ) - θ)
  set Ci := (1 : ℝ≥0) * ((2 * r₁).toNNReal : ℝ≥0) ^ ((1 : ℝ≥0) - (θ : ℝ))
  have hb1 : ∀ x ∈ K₁, ∀ y ∈ K₁, v y 0 ≤ v x 0 →
      |v x 0 - v y 0| ≤ lam⁻¹ * (CH + LP * (Ci + Ca)) * dist x y ^ (θ : ℝ) := by
    intro x hx y hy hle
    have hk := hkey x hx y hy hle
    have e1 : |P x (v x) 0 - P y (v y) 0| ≤ CH * dist x y ^ (θ : ℝ) := by
      rw [← Real.dist_eq]; exact hH'.dist_le hx hy
    have e2 : |v x 1 - v y 1| ≤ Ca * dist x y ^ (θ : ℝ) := by
      rw [← Real.dist_eq]; exact ha'.dist_le hx hy
    have e3 : dist x y ≤ Ci * dist x y ^ (θ : ℝ) := hid'.dist_le hx hy
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    have hLP0 : (0 : ℝ) ≤ LP := LP.coe_nonneg
    have hsum : lam * (v x 0 - v y 0) ≤ (CH + LP * (Ci + Ca)) * dist x y ^ (θ : ℝ) := by
      have : (LP : ℝ) * (dist x y + |v x 1 - v y 1|) ≤
          LP * ((Ci + Ca) * dist x y ^ (θ : ℝ)) := by
        gcongr
        linarith
      nlinarith
    rw [mul_assoc, le_inv_mul_iff₀ hlam]
    linarith
  have hb : HolderOnWith (lam⁻¹ * (CH + LP * (Ci + Ca))).toNNReal θ (fun q => v q 0) K₁ := by
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    rcases le_total (v y 0) (v x 0) with hle | hle
    · exact hb1 x hx y hy hle
    · rw [abs_sub_comm, dist_comm]
      exact hb1 y hy x hx hle
  exact ⟨r₁, _, _, hr₁, hr₁r, lt_min hθ hγ, rgh_holder_of_components hDe hb (h₁.mono hK₁K)⟩

/-- The face normal step from the face flux step. -/
theorem reconstructionFaceNormalHolderStep_of_flux (h : ReconstructionFaceFluxHolderStep) :
    ReconstructionFaceNormalHolderStep := by
  intro P U u ψ v q₀ r γ Kt d h0 hγ h₁
  obtain ⟨r₁, β, K, hr₁, hr₁r, hβ, hH⟩ := h P U u ψ v q₀ r γ Kt d h0 hγ h₁
  obtain ⟨r₂, β', K', hr₂, hr₂r, hβ', h₂⟩ := rgh_normal_of_flux (d.mono hr₁ hr₁r) hγ hβ
    (h₁.mono (rrClosedPatch_mono q₀ hr₁r)) hH
  exact ⟨r₂, β', K', hr₂, hr₂r.trans hr₁r, hβ', h₂⟩

/-- The planar `p`-specific premise from the linear `C^α` premise and the face flux step. -/
theorem reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux {p : ℝ}
    (hLH : ReconstructionFlatDivergenceHolderPremise) (hflux : ReconstructionFaceFluxHolderStep) :
    ReconstructionNoncriticalChartGradientHolderPremise p :=
  reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_face hLH
    (reconstructionFaceNormalHolderStep_of_flux hflux)

end PLaplaceGenus

#print axioms PLaplaceGenus.rgh_normal_of_flux
#print axioms PLaplaceGenus.reconstructionFaceNormalHolderStep_of_flux
#print axioms PLaplaceGenus.reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux
