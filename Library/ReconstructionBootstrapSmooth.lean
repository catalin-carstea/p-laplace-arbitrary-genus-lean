import ReconstructionBootstrapClassical

/-!
# Reconstruction, task 2: the Schauder bootstrap from `C^{2,γ}` to `C^∞`

`reconstructionHolderBootstrapStep_of_schauder` proves `ReconstructionHolderBootstrapStep`
(ours) from the general higher Schauder premise `ReconstructionFlatNondivergenceSchauderPremise`
(Gilbarg–Trudinger, Lemma 6.18 and Theorem 6.19). This is the manuscript's last sentence of the
noncritical argument of `prop:reg`: "We may now use the classical equation
`(D_{ξ_j}P_i)(q, ∂u) ∂_i∂_j u = -(∂_{q_i}P_i)(q, ∂u)` and bootstrap by the interior and boundary
Schauder estimates".

The argument:

1. On a smaller patch `K₁` the gradient values stay in a closed ball `B̄(v q₀, ρ) ⊆ U`; the flux
   `P̃(q, ξ) = P q ξ` is `C^∞` on the compact convex set `T = K₁ × B̄(v q₀, ρ)`, and so is its
   derivative `DP = fderivWithin ℝ P̃ T`.
2. `q ↦ P(q, v q)` is `C¹` on the open patch, so the weak equation gives the classical one
   (`rb_div_eq_zero_of_weak`):
   `∑ᵢⱼ aᵢⱼ ∂ᵢ vⱼ = f` with `aᵢⱼ(q) = DP(q, v q)(0, eⱼ)ᵢ` and `f(q) = -∑ᵢ DP(q, v q)(eᵢ, 0)ᵢ`,
   and `a(q)` is positive because `DP(q, ξ)(0, ·) = D_ξ P(q, ξ)`.
3. If `v ∈ C^{n+1,γ}` then `a, f ∈ C^{n+1,γ}` (`RBHolderC.comp_smooth`), so the premise gives
   `v ∈ C^{n+2,γ}` on a smaller patch.
4. `v ∈ C^n` on a patch gives `u ∈ C^{n+1}` there (`rb_contDiffOn_succ_of_gradient`), so `u` is
   `C^∞` within the closed half plane at `q₀`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem rb_clm_inr_apply (L : ChartPlane × Covector →L[ℝ] Covector) (η : Covector) :
    L (0, η) = η 0 • L (0, Pi.single 0 1) + η 1 • L (0, Pi.single 1 1) := by
  have h : ((0 : ChartPlane), η) = η 0 • ((0 : ChartPlane), (Pi.single 0 1 : Covector)) +
      η 1 • ((0 : ChartPlane), (Pi.single 1 1 : Covector)) := by
    ext j
    · simp
    · fin_cases j <;> simp
  rw [h, map_add, map_smul, map_smul]

theorem rb_clm_pair_apply (L : ChartPlane × Covector →L[ℝ] Covector) (x : ChartPlane)
    (η : Covector) : L (x, η) = L (x, 0) + L (0, η) := by
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- **The Hölder bootstrap step** from the general higher Schauder premise. -/
theorem reconstructionHolderBootstrapStep_of_schauder
    (hG2 : ReconstructionFlatNondivergenceSchauderPremise) :
    ReconstructionHolderBootstrapStep := by
  intro P U u ψ v q₀ r β K γ d hγ hγ1 hv1
  have hγ1' : γ ≤ 1 := hγ1.le
  have hq₀K : q₀ ∈ rrClosedPatch q₀ r := ⟨mem_closedBall_self d.hr.le, d.hq₀⟩
  -- Step 1: a patch on which the gradient stays in a closed ball inside `U`.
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
  have hTc : Convex ℝ T := (rb_convex_rrClosedPatch q₀ r₁).prod (convex_closedBall ξ₀ ρ)
  have hTk : IsCompact T := (rb_isCompact_rrClosedPatch q₀ r₁).prod (isCompact_closedBall ξ₀ ρ)
  have hTu : UniqueDiffOn ℝ T := hU₁.prod (uniqueDiffOn_convex (convex_closedBall ξ₀ ρ)
    ⟨ξ₀, ball_subset_interior_closedBall (mem_ball_self hρ)⟩)
  set Pt : ChartPlane × Covector → Covector := fun z => P z.1 z.2
  have hPT : ContDiffOn ℝ ∞ Pt T := d.hP.mono (prod_mono hK₁K hρU)
  set DP := fderivWithin ℝ Pt T
  have hDP : ContDiffOn ℝ ∞ DP T := hPT.fderivWithin hTu (by simp)
  have hvT : ∀ q ∈ K₁, (q, v q) ∈ T := fun q hq => ⟨hq, ball_subset_closedBall (hvball q hq)⟩
  have hv1' : RBHolderC γ K₁ 1 Covector v := hv1.subset hK₁K hU₁
  set Dv := fderivWithin ℝ v K₁
  -- Step 2: derivatives.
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
  set O₁ := rrPatch q₀ r₁
  have hO₁K₁ : O₁ ⊆ K₁ := rrPatch_subset_rrClosedPatch q₀ r₁
  have hK₁nhds : ∀ q ∈ O₁, K₁ ∈ 𝓝 q := fun q hq =>
    mem_of_superset ((isOpen_rrPatch q₀ r₁).mem_nhds hq) hO₁K₁
  have hvD : ∀ q ∈ O₁, HasFDerivAt v (Dv q) q := fun q hq =>
    (hv1'.2.1 q (hO₁K₁ hq)).hasFDerivWithinAt.hasFDerivAt (hK₁nhds q hq)
  have hPtD : ∀ q ∈ O₁, HasFDerivAt Pt (DP (q, v q)) (q, v q) := fun q hq =>
    (hPT.differentiableOn (by simp) _ (hvT q (hO₁K₁ hq))).hasFDerivWithinAt.hasFDerivAt
      (prod_mem_nhds (hK₁nhds q hq) (closedBall_mem_nhds_of_mem (hvball q (hO₁K₁ hq))))
  set DF : ChartPlane → ChartPlane →L[ℝ] Covector := fun q =>
    (DP (q, v q)).comp ((ContinuousLinearMap.id ℝ ChartPlane).prod (Dv q))
  have hFD : ∀ q ∈ O₁, HasFDerivAt (fun q => P q (v q)) (DF q) q := fun q hq =>
    by
      have hpair : HasFDerivAt (fun x : ChartPlane => (x, v x))
          ((ContinuousLinearMap.id ℝ ChartPlane).prod (Dv q)) q :=
        (hasFDerivAt_id q).prodMk (hvD q hq)
      exact (hPtD q hq).comp q hpair
  have hvc : ContinuousOn v K₁ := (d.hhol.continuousOn d.hβ).mono hK₁K
  have hDvc : ContinuousOn Dv K₁ := by
    obtain ⟨_, _, _, _, hK'⟩ := hv1'
    exact hK'.continuousOn hγ
  have hDFc : ContinuousOn DF O₁ := by
    have h1 : ContinuousOn (fun q => DP (q, v q)) K₁ :=
      hDP.continuousOn.comp (continuousOn_id.prodMk hvc) hvT
    have h2 : ContinuousOn (fun q => (ContinuousLinearMap.id ℝ ChartPlane).prod (Dv q)) K₁ := by
      simp_rw [RBHolderC.id_prod_eq]
      exact continuousOn_const.add
        ((ContinuousLinearMap.continuous _).comp_continuousOn hDvc)
    exact (h1.clm_comp h2).mono hO₁K₁
  have d₁ := d.mono hr₁ hr₁r
  have hdiv := rb_div_eq_zero_of_weak (isOpen_rrPatch q₀ r₁) hFD hDFc
    fun φ hφ _ hφs => d₁.hweak φ hφ hφs
  -- Step 3: the classical nondivergence equation.
  set a : ChartPlane → Mat₂ := fun q i j => DP (q, v q) (0, Pi.single j 1) i
  set f : ChartPlane → ℝ := fun q => -(DP (q, v q) (e 0, 0) 0 + DP (q, v q) (e 1, 0) 1)
  have heqn : ∀ q ∈ O₁, ∑ i, ∑ j,
      a q i j * fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ i) j = f q := by
    intro q hq
    have h := hdiv q hq
    rw [(hvD q hq).fderiv]
    simp only [DF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, Fin.sum_univ_two] at h
    rw [rb_clm_pair_apply (DP (q, v q)) (e 0), rb_clm_pair_apply (DP (q, v q)) (e 1),
      rb_clm_inr_apply (DP (q, v q)) (Dv q (e 0)),
      rb_clm_inr_apply (DP (q, v q)) (Dv q (e 1))] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [a, f, Fin.sum_univ_two]
    linarith
  have hpos : ∀ q ∈ K₁, ∀ η : Covector, η ≠ 0 → 0 < η ⬝ᵥ a q *ᵥ η := by
    intro q hq η hη
    have hmul : a q *ᵥ η = fderiv ℝ (P q) (v q) η := by
      rw [(hPξ q hq (v q) (hvball q hq)).fderiv]
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      rw [rb_clm_inr_apply (DP (q, v q)) η]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul, dotProduct_comm]
    exact d.hPpos q (hK₁K hq) (v q) (d.hvU q (hK₁K hq)) η hη
  have hΨa : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z => DP z (0, Pi.single j 1) i) T :=
    fun i j => contDiffOn_pi.1 (hDP.clm_apply contDiffOn_const) i
  have hΨf : ContDiffOn ℝ ∞ (fun z => -(DP z (e 0, 0) 0 + DP z (e 1, 0) 1)) T :=
    ((contDiffOn_pi.1 (hDP.clm_apply contDiffOn_const) 0).add
      (contDiffOn_pi.1 (hDP.clm_apply contDiffOn_const) 1)).neg
  -- Step 4: the bootstrap.
  have key : ∀ n : ℕ, ∃ r', 0 < r' ∧ r' ≤ r₁ ∧
      RBHolderC γ (rrClosedPatch q₀ r') (n + 1) Covector v := by
    intro n
    induction n with
    | zero => exact ⟨r₁, hr₁, le_rfl, hv1'⟩
    | succ n ih =>
      obtain ⟨r', hr', hr'r₁, hvn⟩ := ih
      have hS₁ : rrClosedPatch q₀ r' ⊆ K₁ := rrClosedPatch_mono q₀ hr'r₁
      have hSK : rrClosedPatch q₀ r' ⊆ rrClosedPatch q₀ r := hS₁.trans hK₁K
      have hSu := rb_uniqueDiffOn_rrClosedPatch d.hq₀ hr'
      have hSc := rb_convex_rrClosedPatch q₀ r'
      have hSD := rb_dist_le_rrClosedPatch (q₀ := q₀) hr'
      have hvT' : ∀ q ∈ rrClosedPatch q₀ r', (q, v q) ∈ T := fun q hq => hvT q (hS₁ hq)
      have ha : ∀ i j, RBHolderC γ (rrClosedPatch q₀ r') (n + 1) ℝ (fun q => a q i j) :=
        fun i j => RBHolderC.comp_smooth hSu hSc hSD hγ1' hTc hTk hTu (hΨa i j) hvT' hvn
      have hf : RBHolderC γ (rrClosedPatch q₀ r') (n + 1) ℝ f :=
        RBHolderC.comp_smooth hSu hSc hSD hγ1' hTc hTk hTu hΨf hvT' hvn
      have hv1S : RBHolderC γ (rrClosedPatch q₀ r') 1 Covector v :=
        hvn.le hSc hSD hγ1' (by omega)
      obtain ⟨r'', hr'', hv''⟩ := hG2 (n + 1) γ hγ hγ1 q₀ r' d.hq₀ hr' a f u ψ v ha
        (fun q hq => hpos q (hS₁ hq)) hf (d.hψ.mono hSK) (d.hu.mono hSK)
        (fun q hq => d.hdu q (rrPatch_mono q₀ (hr'r₁.trans hr₁r) hq)) hv1S
        (fun q hq hq0 => d.hface q (hSK hq) hq0)
        (fun q hq => heqn q (rrPatch_mono q₀ hr'r₁ hq))
      exact ⟨min r'' r', lt_min hr'' hr', (min_le_right _ _).trans hr'r₁,
        hv''.subset (rrClosedPatch_mono q₀ (min_le_left _ _))
          (rb_uniqueDiffOn_rrClosedPatch d.hq₀ (lt_min hr'' hr'))⟩
  -- Step 5: smoothness of `u`.
  rw [contDiffWithinAt_infty]
  intro n
  obtain ⟨r', hr', hr'r₁, hvn⟩ := key n
  have hSK : rrClosedPatch q₀ r' ⊆ rrClosedPatch q₀ r :=
    (rrClosedPatch_mono q₀ hr'r₁).trans hK₁K
  have hvc' : ContDiffOn ℝ n v (rrClosedPatch q₀ r') :=
    (hvn.contDiffOn (rb_uniqueDiffOn_rrClosedPatch d.hq₀ hr') hγ).of_le (by norm_cast; omega)
  have hu' := rb_contDiffOn_succ_of_gradient d.hq₀ hr' (d.hu.mono hSK)
    (fun q hq => d.hdu q (rrPatch_mono q₀ (hr'r₁.trans hr₁r) hq)) n hvc'
  exact ((hu' q₀ ⟨mem_closedBall_self hr'.le, d.hq₀⟩).of_le (by norm_cast; omega))
    |>.mono_of_mem_nhdsWithin (rb_rrClosedPatch_mem_nhdsWithin hr')

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_clm_inr_apply
#print axioms PLaplaceGenus.rb_clm_pair_apply
#print axioms PLaplaceGenus.reconstructionHolderBootstrapStep_of_schauder
