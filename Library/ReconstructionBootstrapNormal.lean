import ReconstructionBootstrapFlux
import ReconstructionBootstrapSmooth

/-!
# Reconstruction, task 2: the normal step

`reconstructionNormalStep` proves `ReconstructionNormalStep` (ours) outright, without any
further premise: if the tangential derivative `w = ∂₁u` is `C^{1,γ}` up to the face, then the
whole gradient `v = ∂u` is `C^{1,γ'}` up to the face with `γ' = min β γ`, on a smaller patch.

Manuscript (proof of `prop:reg`): "the equation now gives `∂₂P₂(q, ∂u) = -∂₁P₁(q, ∂u)` in
distributions … Hence this flux component is `C^{1,β'}` up to the flat face … Since
`∂_{ξ₂}P₂` has a strictly positive lower bound, the implicit function theorem expresses `∂₂u`
smoothly in terms of `q`, `∂₁u` and `P₂(q, ∂u)`. This gives the missing second derivative."
(The normal coordinate is numbered `0` here.)

1. `rb_mixed_partial`: `∂₁v₀ = ∂₀w`, so `v` and the flux `H(q) = P(q, v q)` have continuous
   tangential derivatives.
2. `rb_flux_normal_hasFDerivAt`: the normal flux component `G = H₀` is `C¹` on the open patch.
3. The implicit function theorem (`HasStrictFDerivAt.implicitFunctionOfProdDomain`) applied to
   `(q, ζ) ↦ P(q, ζ e₀ + w(q) e₁)₀ - G(q)` makes `v₀` differentiable on the open patch.
4. Differentiating `G(q) = P(q, v q)₀` gives `∂v₀` explicitly in terms of `(q, v q)`, `∂w` and
   `∂G`, a formula continuous up to the face; so `v` is differentiable within the closed patch
   and its derivative is `min β γ`-Hölder (`RBHolderC` algebra).
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

namespace RBHolderC

theorem sub {k : ℕ} {S : Set ChartPlane} {γ : ℝ≥0} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : ChartPlane → F} (hSu : UniqueDiffOn ℝ S)
    (hf : RBHolderC γ S k F f) (hg : RBHolderC γ S k F g) :
    RBHolderC γ S k F (fun x => f x - g x) :=
  congr (fun x _ => by simp [sub_eq_add_neg])
    (add hSu hf (clm hSu (-ContinuousLinearMap.id ℝ F) hg))

theorem zero_of_le {S : Set ChartPlane} {γ γ' : ℝ≥0} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ChartPlane → F} {D : ℝ≥0}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (h : γ' ≤ γ) (hf : RBHolderC γ S 0 F f) :
    RBHolderC γ' S 0 F f := by
  obtain ⟨hM, K, hK⟩ := hf
  refine ⟨hM, _, hK.of_le (D := D) (fun x hx y hy => ?_) h⟩
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hD x hx y hy)

theorem inv {S : Set ChartPlane} {γ : ℝ≥0} {f : ChartPlane → ℝ} {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x ∈ S, m ≤ f x) (hf : RBHolderC γ S 0 ℝ f) :
    RBHolderC γ S 0 ℝ (fun x => (f x)⁻¹) := by
  obtain ⟨_, K, hK⟩ := hf
  refine ⟨⟨m⁻¹, fun x hx => ?_⟩, K * Real.toNNReal ((m ^ 2)⁻¹),
    HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · have hx' := hfm x hx
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hm.trans_le hx')]
    exact inv_anti₀ hm hx'
  · have hx' := hfm x hx
    have hy' := hfm y hy
    have hfx : 0 < f x := hm.trans_le hx'
    have hfy : 0 < f y := hm.trans_le hy'
    have hd : dist (f x) (f y) ≤ K * dist x y ^ (γ : ℝ) := hK.dist_le hx hy
    rw [Real.dist_eq] at hd
    rw [Real.dist_eq, inv_sub_inv hfx.ne' hfy.ne', abs_div, abs_of_pos (mul_pos hfx hfy),
      NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), abs_sub_comm]
    have hmm : m ^ 2 ≤ f x * f y := by nlinarith
    have hm2 : 0 < m ^ 2 := by positivity
    calc |f x - f y| / (f x * f y) ≤ |f x - f y| / m ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) hm2 hmm
      _ ≤ K * dist x y ^ (γ : ℝ) / m ^ 2 := by gcongr
      _ = K * (m ^ 2)⁻¹ * dist x y ^ (γ : ℝ) := by field_simp

end RBHolderC

/-- **Implicit differentiability.** If `g(x, y x)` is locally constant, `g` is strictly
differentiable at `(q, y q)` with nonzero partial derivative in the second slot, and `y` is
continuous at `q`, then `y` is differentiable at `q`. -/
theorem rb_differentiableAt_of_implicit {g : ChartPlane × ℝ → ℝ}
    {g' : ChartPlane × ℝ →L[ℝ] ℝ} {y : ChartPlane → ℝ} {q : ChartPlane}
    (hg : HasStrictFDerivAt g g' (q, y q)) (hg2 : g' (0, 1) ≠ 0) (hy : ContinuousAt y q)
    (heq : ∀ᶠ x in 𝓝 q, g (x, y x) = g (q, y q)) : DifferentiableAt ℝ y q := by
  have hlin : ∀ t : ℝ, g' (0, t) = t * g' (0, 1) := fun t => by
    rw [show ((0 : ChartPlane), t) = t • ((0 : ChartPlane), (1 : ℝ)) by simp, map_smul,
      smul_eq_mul]
  have hinv : (g' ∘L ContinuousLinearMap.inr ℝ ChartPlane ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (g' (0, 1))⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [hlin]
      field_simp
    · ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hlin]
      field_simp
  have h1 := hg.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hc : Tendsto (fun x => (x, y x)) (𝓝 q) (𝓝 (q, y q)) :=
    (continuousAt_id.prodMk hy).tendsto
  have hφy : y =ᶠ[𝓝 q] hg.implicitFunctionOfProdDomain hinv := by
    filter_upwards [hc.eventually h1, heq] with x hx hx'
    exact (hx.1 hx').symm
  exact (hg.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).differentiableAt
    |>.congr_of_eventuallyEq hφy

/-- A field continuous on the closed patch, differentiable on the open patch with a derivative
field continuous on the closed patch, is differentiable within the closed patch. -/
theorem rb_hasFDerivWithinAt_closedPatch {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ChartPlane → F} {Df : ChartPlane → ChartPlane →L[ℝ] F} {q₀ : ChartPlane} {r : ℝ}
    (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r) (hf : ContinuousOn f (rrClosedPatch q₀ r))
    (hDf : ∀ q ∈ rrPatch q₀ r, HasFDerivAt f (Df q) q)
    (hDfc : ContinuousOn Df (rrClosedPatch q₀ r)) :
    ∀ q ∈ rrClosedPatch q₀ r, HasFDerivWithinAt f (Df q) (rrClosedPatch q₀ r) q := by
  intro q hq
  have hsub := rb_rrClosedPatch_subset_closure hq₀ hr
  have hcl : closure (rrPatch q₀ r) ⊆ rrClosedPatch q₀ r :=
    (rb_isClosed_rrClosedPatch q₀ r).closure_subset_iff.2 (rrPatch_subset_rrClosedPatch q₀ r)
  refine (hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hDf y hy).differentiableAt.differentiableWithinAt) (rb_convex_rrPatch q₀ r)
    (isOpen_rrPatch q₀ r) (fun y hy => (hf y (hcl hy)).mono (rrPatch_subset_rrClosedPatch q₀ r))
    ?_).mono hsub
  refine ((hDfc q hq).mono (rrPatch_subset_rrClosedPatch q₀ r)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hDf y hy).fderiv.symm

theorem rb_covector_eq (ξ : Covector) :
    ξ = ξ 0 • (Pi.single 0 1 : Covector) + ξ 1 • (Pi.single 1 1 : Covector) := by
  ext i
  fin_cases i <;> simp

/-- **The normal step**, proved outright. -/
theorem reconstructionNormalStep : ReconstructionNormalStep := by
  intro P U u ψ v q₀ r β K γ d hγ hγ1 hw1
  have hq₀K : q₀ ∈ rrClosedPatch q₀ r := ⟨mem_closedBall_self d.hr.le, d.hq₀⟩
  -- Step 0: a patch on which the gradient stays in a closed ball inside `U`.
  set ξ₀ := v q₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 d.hU ξ₀ (d.hvU q₀ hq₀K)
  set ρ := ε / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρU : closedBall ξ₀ ρ ⊆ U :=
    (closedBall_subset_ball (by rw [hρdef]; linarith)).trans hεU
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousWithinAt_iff.1
    ((d.hhol.continuousOn d.hβ) q₀ hq₀K) ρ hρ
  set r₁ := min (δ / 2) r with hr₁def
  have hr₁ : 0 < r₁ := lt_min (by positivity) d.hr
  have hr₁r : r₁ ≤ r := min_le_right _ _
  set K₁ := rrClosedPatch q₀ r₁
  have hK₁K : K₁ ⊆ rrClosedPatch q₀ r := rrClosedPatch_mono q₀ hr₁r
  have hvball : ∀ q ∈ K₁, v q ∈ ball ξ₀ ρ := fun q hq =>
    hδv (hK₁K hq) (lt_of_le_of_lt hq.1 (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  set T : Set (ChartPlane × Covector) := K₁ ×ˢ closedBall ξ₀ ρ
  have hU₁ : UniqueDiffOn ℝ K₁ := rb_uniqueDiffOn_rrClosedPatch d.hq₀ hr₁
  have hSc := rb_convex_rrClosedPatch q₀ r₁
  have hSD := rb_dist_le_rrClosedPatch (q₀ := q₀) hr₁
  have hK₁k := rb_isCompact_rrClosedPatch q₀ r₁
  have hTc : Convex ℝ T := hSc.prod (convex_closedBall ξ₀ ρ)
  have hTk : IsCompact T := hK₁k.prod (isCompact_closedBall ξ₀ ρ)
  have hTu : UniqueDiffOn ℝ T := hU₁.prod (uniqueDiffOn_convex (convex_closedBall ξ₀ ρ)
    ⟨ξ₀, ball_subset_interior_closedBall (mem_ball_self hρ)⟩)
  set Pt : ChartPlane × Covector → Covector := fun z => P z.1 z.2
  have hPT : ContDiffOn ℝ ∞ Pt T := d.hP.mono (prod_mono hK₁K hρU)
  set DP := fderivWithin ℝ Pt T
  have hDP : ContDiffOn ℝ ∞ DP T := hPT.fderivWithin hTu (by simp)
  have hvT : ∀ q ∈ K₁, (q, v q) ∈ T := fun q hq => ⟨hq, ball_subset_closedBall (hvball q hq)⟩
  set O₁ := rrPatch q₀ r₁
  have hO₁ : IsOpen O₁ := isOpen_rrPatch q₀ r₁
  have hO₁K₁ : O₁ ⊆ K₁ := rrPatch_subset_rrClosedPatch q₀ r₁
  have hK₁nhds : ∀ q ∈ O₁, K₁ ∈ 𝓝 q := fun q hq =>
    mem_of_superset (hO₁.mem_nhds hq) hO₁K₁
  have hvc : ContinuousOn v K₁ := (d.hhol.continuousOn d.hβ).mono hK₁K
  have hd₁ := d.mono hr₁ hr₁r
  have hdu₁ : ∀ q ∈ O₁, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q :=
    fun q hq => d.hdu q (rrPatch_mono q₀ hr₁r hq)
  -- the flux and its derivative
  have hTn : ∀ q ∈ O₁, T ∈ 𝓝 (q, v q) := fun q hq =>
    prod_mem_nhds (hK₁nhds q hq) (closedBall_mem_nhds_of_mem (hvball q (hO₁K₁ hq)))
  have hPtD : ∀ q ∈ O₁, HasStrictFDerivAt Pt (DP (q, v q)) (q, v q) := by
    intro q hq
    have h := (hPT.contDiffAt (hTn q hq)).hasStrictFDerivAt_fderiv (by simp)
    rwa [← fderivWithin_of_mem_nhds (hTn q hq)] at h
  have hPξ : ∀ q ∈ K₁, ∀ ξ ∈ ball ξ₀ ρ,
      HasFDerivAt (P q) ((DP (q, ξ)).comp (ContinuousLinearMap.inr ℝ ChartPlane Covector)) ξ := by
    intro q hq ξ hξ
    have h := (hPT.differentiableOn (by simp) (q, ξ)
      ⟨hq, ball_subset_closedBall hξ⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun ξ' => Pt (q, ξ'))
        ((DP (q, ξ)).comp (ContinuousLinearMap.inr ℝ ChartPlane Covector))
        (closedBall ξ₀ ρ) ξ :=
      h.comp ξ (hasFDerivAt_prodMk_right q ξ).hasFDerivWithinAt fun ξ' hξ' => ⟨hq, hξ'⟩
    exact h2.hasFDerivAt (closedBall_mem_nhds_of_mem hξ)
  set ε0 : Covector := Pi.single 0 1
  set ε1 : Covector := Pi.single 1 1
  set c0 : ChartPlane → ℝ := fun q => DP (q, v q) (0, ε0) 0
  set c1 : ChartPlane → ℝ := fun q => DP (q, v q) (0, ε1) 0
  have hc0pos : ∀ q ∈ K₁, 0 < c0 q := by
    intro q hq
    have h := d.hPpos q (hK₁K hq) (v q) (d.hvU q (hK₁K hq)) ε0 (by simp [ε0])
    rw [(hPξ q hq (v q) (hvball q hq)).fderiv] at h
    simpa [ε0, dotProduct_single] using h
  -- the tangential derivative `w = ∂₁u`
  set w : ChartPlane → ℝ := fun q => v q 1
  have hw1' : RBHolderC γ K₁ 1 ℝ w := hw1.subset hK₁K hU₁
  set Dw := fderivWithin ℝ w K₁
  have hwD : ∀ q ∈ O₁, HasFDerivAt w (Dw q) q := fun q hq =>
    (hw1'.2.1 q (hO₁K₁ hq)).hasFDerivWithinAt.hasFDerivAt (hK₁nhds q hq)
  have hDwc : ContinuousOn Dw K₁ := by
    obtain ⟨_, _, _, _, hK'⟩ := hw1'
    exact hK'.continuousOn hγ
  -- Step 1: the mixed partial derivative, and the tangential derivative of the flux
  have hmix := rb_mixed_partial hO₁ hdu₁ hwD (hDwc.mono hO₁K₁)
  set V1 : ChartPlane → Covector := fun q => ![Dw q (e 0), Dw q (e 1)]
  have hV1c : ContinuousOn V1 K₁ := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact hDwc.clm_apply continuousOn_const
    · exact hDwc.clm_apply continuousOn_const
  have hvline : ∀ q ∈ O₁, HasDerivAt (fun t : ℝ => v (q + t • e 1)) (V1 q) 0 := by
    intro q hq
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hmix q hq
    · exact (hwD q hq).hasLineDerivAt (e 1)
  set L : ChartPlane → Covector := fun q => DP (q, v q) (e 1, V1 q)
  have hHline : ∀ q ∈ O₁, HasLineDerivAt ℝ (fun x => P x (v x)) (L q) q (e 1) := by
    intro q hq
    have hcurve : HasDerivAt (fun t : ℝ => (q + t • e 1, v (q + t • e 1))) (e 1, V1 q) 0 := by
      refine HasDerivAt.prodMk ?_ (hvline q hq)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add q
    exact (hPtD q hq).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  have hXc : ContinuousOn (fun q => DP (q, v q)) K₁ :=
    hDP.continuousOn.comp (continuousOn_id.prodMk hvc) hvT
  have hLc : ContinuousOn L K₁ := hXc.clm_apply (continuousOn_const.prodMk hV1c)
  have hHc : ContinuousOn (fun x => P x (v x)) O₁ :=
    (hPT.continuousOn.comp (continuousOn_id.prodMk hvc) hvT).mono hO₁K₁
  -- Step 2: the normal flux component is `C¹`
  have hG := rb_flux_normal_hasFDerivAt hO₁ hHc hHline (hLc.mono hO₁K₁)
    (fun φ hφ _ hφs => hd₁.hweak φ hφ hφs)
  set swap : Covector →L[ℝ] Covector := ContinuousLinearMap.pi
    ![-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1),
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0]
  have hswap : ∀ ξ : Covector, swap ξ = ![-(ξ 1), ξ 0] := fun ξ => by
    ext i
    fin_cases i <;> simp [swap]
  set DG : ChartPlane → ChartPlane →L[ℝ] ℝ := fun q => rbLin (swap (L q))
  have hG' : ∀ q ∈ O₁, HasFDerivAt (fun y => P y (v y) 0) (DG q) q := fun q hq => by
    simpa [DG, hswap] using hG q hq
  have hDGc : ContinuousOn DG K₁ :=
    rbLin.continuous.comp_continuousOn (swap.continuous.comp_continuousOn hLc)
  -- Step 3: the implicit function theorem makes `v₀` differentiable
  have hv0diff : ∀ q ∈ O₁, DifferentiableAt ℝ (fun x => v x 0) q := by
    intro q hq
    have hGs : HasStrictFDerivAt (fun y => P y (v y) 0) (DG q) q :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (eventually_of_mem (hO₁.mem_nhds hq) hG') ((hDGc q (hO₁K₁ hq)).continuousAt
          (hK₁nhds q hq))
    have hws : HasStrictFDerivAt w (Dw q) q :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (eventually_of_mem (hO₁.mem_nhds hq) hwD) ((hDwc q (hO₁K₁ hq)).continuousAt
          (hK₁nhds q hq))
    set m : ChartPlane × ℝ → ChartPlane × Covector := fun p => (p.1, p.2 • ε0 + w p.1 • ε1)
    have hm : HasStrictFDerivAt m ((ContinuousLinearMap.fst ℝ ChartPlane ℝ).prod
        ((ContinuousLinearMap.snd ℝ ChartPlane ℝ).smulRight ε0 +
          ((Dw q).comp (ContinuousLinearMap.fst ℝ ChartPlane ℝ)).smulRight ε1))
        (q, v q 0) :=
      hasStrictFDerivAt_fst.prodMk ((hasStrictFDerivAt_snd.smul_const ε0).add
        ((hws.comp (q, v q 0) hasStrictFDerivAt_fst).smul_const ε1))
    have hmv : ∀ x, m (x, v x 0) = (x, v x) := fun x => by
      simp only [m, w, ε0, ε1]
      rw [← rb_covector_eq]
    have hPq := hPtD q hq
    rw [← hmv q] at hPq
    have hg := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasStrictFDerivAt.comp
      (q, v q 0) (hPq.comp (q, v q 0) hm)).sub (hGs.comp (q, v q 0) hasStrictFDerivAt_fst)
    refine rb_differentiableAt_of_implicit hg ?_
      ((continuous_apply 0).continuousAt.comp ((hvc q (hO₁K₁ hq)).continuousAt (hK₁nhds q hq)))
      (Eventually.of_forall fun x => ?_)
    · have := (hc0pos q (hO₁K₁ hq)).ne'
      simpa [c0, ε0, hmv q] using this
    · show Pt (m (x, v x 0)) 0 - P x (v x) 0 = Pt (m (q, v q 0)) 0 - P q (v q) 0
      rw [hmv x, hmv q]
      simp [Pt]
  -- Step 4: the explicit derivative of `v₀`
  set Bq : ChartPlane → ChartPlane →L[ℝ] ℝ := fun q =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      ((DP (q, v q)).comp (ContinuousLinearMap.inl ℝ ChartPlane Covector))
  set D0 : ChartPlane → ChartPlane →L[ℝ] ℝ := fun q =>
    (c0 q)⁻¹ • (DG q - Bq q - c1 q • Dw q)
  have hv0D : ∀ q ∈ O₁, HasFDerivAt (fun x => v x 0) (D0 q) q := by
    intro q hq
    have hd0 := (hv0diff q hq).hasFDerivAt
    set A := fderiv ℝ (fun x => v x 0) q
    have hvq : HasFDerivAt v (ContinuousLinearMap.pi ![A, Dw q]) q := by
      refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · convert hd0 using 1
        ext y; simp
      · convert hwD q hq using 1
        ext y; simp
    have hpair : HasFDerivAt (fun x : ChartPlane => (x, v x))
        ((ContinuousLinearMap.id ℝ ChartPlane).prod (ContinuousLinearMap.pi ![A, Dw q])) q :=
      (hasFDerivAt_id q).prodMk hvq
    have hchain := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp
      q ((hPtD q hq).hasFDerivAt.comp q hpair)
    have huniq := (hG' q hq).unique hchain
    have hA : A = D0 q := by
      ext1 y
      have hy := congrArg (fun T => T y) huniq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply] at hy
      rw [rb_clm_pair_apply, rb_clm_inr_apply] at hy
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.pi_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hy
      have hc := (hc0pos q (hO₁K₁ hq)).ne'
      simp only [D0, Bq, c0, c1, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      simp only [c0, ε0] at hc
      simp only [ε0, ε1, ← div_eq_inv_mul]
      rw [eq_div_iff hc]
      linarith
    rwa [hA] at hd0
  set Dv : ChartPlane → ChartPlane →L[ℝ] Covector := fun q =>
    ContinuousLinearMap.pi ![D0 q, Dw q]
  have hvD : ∀ q ∈ O₁, HasFDerivAt v (Dv q) q := by
    intro q hq
    refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · convert hv0D q hq using 1
      ext y; simp [Dv]
    · convert hwD q hq using 1
      ext y; simp [Dv]
  -- Step 5: Hölder continuity of the derivative, up to the face
  set γ' : ℝ≥0 := min β γ
  have hγ' : 0 < γ' := lt_min d.hβ hγ
  have hγ'1 : γ' < 1 := (min_le_right _ _).trans_lt hγ1
  have hγ'1' : γ' ≤ 1 := hγ'1.le
  obtain ⟨Mv, hMv⟩ := hK₁k.exists_bound_of_continuousOn hvc
  have hv0 : RBHolderC γ' K₁ 0 Covector v :=
    RBHolderC.zero_of_le hSD (min_le_left _ _) ⟨⟨Mv, hMv⟩, K, d.hhol.mono hK₁K⟩
  have hX : RBHolderC γ' K₁ 0 _ (fun q => DP (q, v q)) :=
    RBHolderC.comp_smooth hU₁ hSc hSD hγ'1' hTc hTk hTu hDP hvT hv0
  have hY : RBHolderC γ' K₁ 0 _ Dw := RBHolderC.zero_of_le hSD (min_le_right _ _) hw1'.2.2
  have hev : ∀ z : ChartPlane × Covector,
      RBHolderC γ' K₁ 0 ℝ (fun q => DP (q, v q) z 0) := fun z =>
    (hX.clm hU₁ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.apply ℝ Covector z))).congr (fun q _ => by simp)
  have hc0 : RBHolderC γ' K₁ 0 ℝ c0 := hev (0, ε0)
  have hc1 : RBHolderC γ' K₁ 0 ℝ c1 := hev (0, ε1)
  have hc0c : ContinuousOn c0 K₁ :=
    (continuous_apply 0).comp_continuousOn (hXc.clm_apply continuousOn_const)
  obtain ⟨q1, hq1, hmin⟩ := IsCompact.exists_isMinOn hK₁k ⟨q₀, mem_closedBall_self hr₁.le, d.hq₀⟩ hc0c
  have hc0inv : RBHolderC γ' K₁ 0 ℝ (fun q => (c0 q)⁻¹) :=
    RBHolderC.inv (hc0pos q1 hq1) (fun q hq => hmin hq) hc0
  set Φ : (ChartPlane →L[ℝ] ℝ) →L[ℝ] Covector := ContinuousLinearMap.pi
    ![ContinuousLinearMap.apply ℝ ℝ (e 0), ContinuousLinearMap.apply ℝ ℝ (e 1)]
  have hΦ : ∀ M, Φ M = ![M (e 0), M (e 1)] := fun M => by
    ext i
    fin_cases i <;> simp [Φ]
  set B₁ := (ContinuousLinearMap.apply ℝ Covector (E' := ChartPlane × Covector)).comp
    ((ContinuousLinearMap.inr ℝ ChartPlane Covector).comp Φ)
  have hL : RBHolderC γ' K₁ 0 Covector L := by
    refine ((RBHolderC.bilinear hU₁ hSc hSD hγ'1' B₁ hY hX).add hU₁
      (hX.clm hU₁ (ContinuousLinearMap.apply ℝ Covector (e 1, 0)))).congr (fun q _ => ?_)
    show _ = DP (q, v q) (e 1, V1 q)
    rw [rb_clm_pair_apply (DP (q, v q)) (e 1) (V1 q), add_comm]
    simp [B₁, hΦ, V1]
  have hDG : RBHolderC γ' K₁ 0 _ DG :=
    (hL.clm hU₁ (rbLin.comp swap)).congr (fun q _ => by simp [DG])
  set Ξ := (ContinuousLinearMap.compL ℝ ChartPlane Covector ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)).comp
    ((ContinuousLinearMap.compL ℝ ChartPlane (ChartPlane × Covector) Covector).flip
      (ContinuousLinearMap.inl ℝ ChartPlane Covector))
  have hBq : RBHolderC γ' K₁ 0 _ Bq :=
    (hX.clm hU₁ Ξ).congr (fun q _ => by ext y; simp [Ξ, Bq])
  have hc1Dw : RBHolderC γ' K₁ 0 _ (fun q => c1 q • Dw q) :=
    (RBHolderC.bilinear hU₁ hSc hSD hγ'1' (ContinuousLinearMap.lsmul ℝ ℝ) hc1 hY).congr
      (fun q _ => by simp)
  have hE := ((hDG.sub hU₁ hBq).sub hU₁ hc1Dw)
  have hD0 : RBHolderC γ' K₁ 0 _ D0 :=
    (RBHolderC.bilinear hU₁ hSc hSD hγ'1' (ContinuousLinearMap.lsmul ℝ ℝ) hc0inv hE).congr
      (fun q _ => by simp [D0])
  set ι : Fin 2 → (ChartPlane →L[ℝ] ℝ) →L[ℝ] (ChartPlane →L[ℝ] Covector) := fun i =>
    ContinuousLinearMap.compL ℝ ChartPlane ℝ Covector
      (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) i)
  have hDv : RBHolderC γ' K₁ 0 _ Dv := by
    refine ((hD0.clm hU₁ (ι 0)).add hU₁ (hY.clm hU₁ (ι 1))).congr (fun q _ => ?_)
    ext y i
    fin_cases i <;> simp [Dv, ι]
  have hDvc : ContinuousOn Dv K₁ := by
    obtain ⟨_, _, hK'⟩ := hDv
    exact hK'.continuousOn hγ'
  have hvwithin := rb_hasFDerivWithinAt_closedPatch d.hq₀ hr₁ hvc hvD hDvc
  refine ⟨γ', r₁, hγ', hγ'1, hr₁, hr₁r, ⟨Mv, hMv⟩,
    fun q hq => (hvwithin q hq).differentiableWithinAt,
    hDv.congr (fun q hq => ((hvwithin q hq).fderivWithin (hU₁ q hq)).symm)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.RBHolderC.sub
#print axioms PLaplaceGenus.RBHolderC.zero_of_le
#print axioms PLaplaceGenus.RBHolderC.inv
#print axioms PLaplaceGenus.rb_hasFDerivWithinAt_closedPatch
#print axioms PLaplaceGenus.rb_differentiableAt_of_implicit
#print axioms PLaplaceGenus.reconstructionNormalStep
