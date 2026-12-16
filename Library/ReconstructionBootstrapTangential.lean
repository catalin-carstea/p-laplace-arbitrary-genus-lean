import ReconstructionBootstrapUniform

/-!
# Reconstruction, task 2: the tangential step

`reconstructionTangentialStep_of_schauder` proves `ReconstructionTangentialStep` (ours) from the
general flat-boundary Schauder estimate for divergence-form equations,
`ReconstructionFlatDivergenceSchauderPremise` (Gilbarg–Trudinger, Theorems 8.32 and 8.33).

Manuscript (proof of `prop:reg`): "Let `e` be tangent to the flat face … the difference quotient
`v_h = (u(q + h e) - u(q)) / h` solves `div(B_h ∂v_h + F_h) = 0` … The coefficients `B_h` and `F_h`
are uniformly `C^{0,β}` … the Schauder estimate gives uniform `C^{1,β}` bounds for `v_h` …
Passing to the limit gives the second derivatives involving the direction `e`."

1. On a patch `K₁` the gradient takes values in a closed ball `B̄(v q₀, ρ)` with `B(v q₀, 2ρ) ⊆ U`;
   on `T = K₁ × B̄(v q₀, ρ)` the flux is smooth, its derivative `DP` is bounded and Lipschitz, and
   its `ξ`-part is uniformly coercive (`rb_exists_coercive`).
2. For `0 < h ≤ r₁/2` the difference quotient `v_h` solves, on the patch of radius `r₁/2`, the
   divergence-form equation with coefficients the path averages `B_h`, `F_h` of `DP`
   (`rr_differenceQuotient_weak`), with uniform bounds (`rb_pathIntegral_holder`,
   `rb_pathIntegral_coercive`) and smooth boundary values (the difference quotient of `ψ`).
3. The Schauder premise bounds the gradient of `v_h` in `C^{0,β₁}` uniformly in `h`, with
   `β₁ = min β (1/2)`.
4. `rb_gradient_limit` along `h_n → 0` makes `∂₁u` `C^{1,β₁}` up to the face.
-/

noncomputable section

open Set Filter Metric MeasureTheory Matrix
open scoped NNReal ContDiff Topology Interval

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem rb_shift_coord (q : ChartPlane) (s : ℝ) : (q + s • e 1) 0 = q 0 := by
  simp [EuclideanSpace.basisFun_apply]

theorem rb_dist_shift (q : ChartPlane) (s : ℝ) : dist (q + s • e 1) q = |s| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, rb_norm_basis, mul_one, Real.norm_eq_abs]

theorem rb_shift_mem_closed {q₀ q : ChartPlane} {r₁ r₂ s : ℝ}
    (hq : q ∈ rrClosedPatch q₀ r₂) (hs : |s| ≤ r₁ - r₂) : q + s • e 1 ∈ rrClosedPatch q₀ r₁ := by
  refine ⟨?_, ?_⟩
  · have h1 := dist_triangle (q + s • e 1) q q₀
    rw [rb_dist_shift] at h1
    have h2 : dist q q₀ ≤ r₂ := hq.1
    rw [mem_closedBall]
    linarith
  · show 0 ≤ (q + s • e 1) 0
    rw [rb_shift_coord]
    exact hq.2

theorem rb_shift_mem_open {q₀ q : ChartPlane} {r₁ r₂ s : ℝ}
    (hq : q ∈ rrPatch q₀ r₂) (hs : |s| ≤ r₁ - r₂) : q + s • e 1 ∈ rrPatch q₀ r₁ := by
  refine ⟨?_, ?_⟩
  · have h1 := dist_triangle (q + s • e 1) q q₀
    rw [rb_dist_shift] at h1
    have h2 : dist q q₀ < r₂ := hq.1
    rw [mem_ball]
    linarith
  · show 0 < (q + s • e 1) 0
    rw [rb_shift_coord]
    exact hq.2

theorem rb_rrPath_fst (q e' : ChartPlane) (h : ℝ) (ξ₀ ξ₁ : Covector) (t : ℝ) :
    (rrPath q e' h ξ₀ ξ₁ t).1 = q + (t * h) • e' := rfl

theorem rb_rrPath_snd (q e' : ChartPlane) (h : ℝ) (ξ₀ ξ₁ : Covector) (t : ℝ) :
    (rrPath q e' h ξ₀ ξ₁ t).2 = (1 - t) • ξ₀ + t • ξ₁ := rfl

theorem rb_abs_mul_le {t h h₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hh₀ : h ≤ h₀) :
    |t * h| ≤ h₀ := by
  rw [abs_of_nonneg (mul_nonneg ht.1 hh.le)]
  nlinarith [ht.1, ht.2]

/-- The difference quotient of a function with Lipschitz derivative is Lipschitz, uniformly in
the step. -/
theorem rb_diffQuot_lipschitz {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S K₁ : Set ChartPlane} (hSc : Convex ℝ S) {Γ : ChartPlane → X}
    {DΓ : ChartPlane → ChartPlane →L[ℝ] X} {L : ℝ≥0}
    (hΓ : ∀ z ∈ K₁, HasFDerivWithinAt Γ (DΓ z) K₁ z) (hDΓ : LipschitzOnWith L DΓ K₁)
    {h : ℝ} (hh : 0 < h) (hS : S ⊆ K₁) (hSh : ∀ z ∈ S, z + h • e 1 ∈ K₁)
    {x y : ChartPlane} (hx : x ∈ S) (hy : y ∈ S) :
    ‖h⁻¹ • (Γ (x + h • e 1) - Γ x) - h⁻¹ • (Γ (y + h • e 1) - Γ y)‖ ≤ L * ‖x - y‖ := by
  have hF : ∀ z ∈ S, HasFDerivWithinAt (fun z => Γ (z + h • e 1) - Γ z)
      (DΓ (z + h • e 1) - DΓ z) S z := by
    intro z hz
    have h1 : HasFDerivWithinAt (fun z => Γ (z + h • e 1)) (DΓ (z + h • e 1)) S z := by
      have htr : HasFDerivWithinAt (fun z : ChartPlane => z + h • e 1)
          (ContinuousLinearMap.id ℝ ChartPlane) S z :=
        ((hasFDerivAt_id z).add_const (h • e 1)).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (Γ ∘ fun z : ChartPlane => z + h • e 1)
          ((DΓ (z + h • e 1)).comp (ContinuousLinearMap.id ℝ ChartPlane)) S z :=
        HasFDerivWithinAt.comp z (hΓ (z + h • e 1) (hSh z hz)) htr (fun w hw => hSh w hw)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    exact h1.sub ((hΓ z (hS hz)).mono hS)
  have hb : ∀ z ∈ S, ‖DΓ (z + h • e 1) - DΓ z‖ ≤ L * h := fun z hz => by
    rw [← dist_eq_norm]
    refine (hDΓ.dist_le_mul _ (hSh z hz) _ (hS hz)).trans ?_
    rw [rb_dist_shift, abs_of_pos hh]
  have hmv := hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hb hy hx
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  calc h⁻¹ * ‖Γ (x + h • e 1) - Γ x - (Γ (y + h • e 1) - Γ y)‖ ≤ h⁻¹ * (L * h * ‖x - y‖) := by
        gcongr
    _ = L * ‖x - y‖ := by field_simp

/-- The difference quotient of a Lipschitz function is bounded, uniformly in the step. -/
theorem rb_diffQuot_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K₁ : Set ChartPlane} {Γ : ChartPlane → X} {L : ℝ≥0} (hΓ : LipschitzOnWith L Γ K₁)
    {h : ℝ} (hh : 0 < h) {x : ChartPlane} (hx : x ∈ K₁) (hxh : x + h • e 1 ∈ K₁) :
    ‖h⁻¹ • (Γ (x + h • e 1) - Γ x)‖ ≤ L := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le, ← dist_eq_norm]
  calc h⁻¹ * dist (Γ (x + h • e 1)) (Γ x) ≤ h⁻¹ * (L * dist (x + h • e 1) x) := by
        gcongr
        exact hΓ.dist_le_mul _ hxh _ hx
    _ = L := by rw [rb_dist_shift, abs_of_pos hh]; field_simp

/-- **The tangential step** from the general flat-boundary divergence-form Schauder premise. -/
theorem reconstructionTangentialStep_of_schauder
    (hG1 : ReconstructionFlatDivergenceSchauderPremise) : ReconstructionTangentialStep := by
  intro P U u ψ v q₀ r β K d
  have hq₀K : q₀ ∈ rrClosedPatch q₀ r := ⟨mem_closedBall_self d.hr.le, d.hq₀⟩
  -- Step 1: the patch, the compact set `T` and the flux derivative.
  set ξ₀ := v q₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 d.hU ξ₀ (d.hvU q₀ hq₀K)
  set ρ := ε / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρε : ρ < ε := by rw [hρdef]; linarith
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousWithinAt_iff.1
    ((d.hhol.continuousOn d.hβ) q₀ hq₀K) ρ hρ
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
  have hvc : ContinuousOn v (rrClosedPatch q₀ r) := d.hhol.continuousOn d.hβ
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
  -- bounds on `DP`
  obtain ⟨MDP, hMDP⟩ := hTk.exists_bound_of_continuousOn hDP.continuousOn
  obtain ⟨LDP, hLDP⟩ := hDP.exists_lipschitzOnWith (by simp) hTc hTk
  set ιr := ContinuousLinearMap.inr ℝ ChartPlane Covector
  set z₁ : ChartPlane × Covector := (e 1, 0)
  set Ψf : ChartPlane × Covector → Covector := fun z => DP z z₁
  have hQL : LipschitzOnWith (LDP * ‖ιr‖₊) Q T := LipschitzOnWith.of_dist_le_mul
    fun x hx y hy => by
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      calc ‖(DP x - DP y).comp ιr‖ ≤ ‖DP x - DP y‖ * ‖ιr‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ LDP * dist x y * ‖ιr‖ := by
            gcongr; rw [← dist_eq_norm]; exact hLDP.dist_le_mul x hx y hy
        _ = _ := by push_cast; ring
  have hQM : ∀ z ∈ T, ‖Q z‖ ≤ MDP * ‖ιr‖ := fun z hz =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hMDP z hz)
  have hΨfL : LipschitzOnWith (LDP * ‖z₁‖₊) Ψf T := LipschitzOnWith.of_dist_le_mul
    fun x hx y hy => by
      rw [dist_eq_norm, ← sub_apply]
      calc ‖(DP x - DP y) z₁‖ ≤ ‖DP x - DP y‖ * ‖z₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ LDP * dist x y * ‖z₁‖ := by
            gcongr; rw [← dist_eq_norm]; exact hLDP.dist_le_mul x hx y hy
        _ = _ := by push_cast; ring
  have hΨfM : ∀ z ∈ T, ‖Ψf z‖ ≤ MDP * ‖z₁‖ := fun z hz =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hMDP z hz)
  -- Step 2: radii, exponents and the boundary data.
  set r₂ := r₁ / 2 with hr₂def
  have hr₂ : 0 < r₂ := by positivity
  have hr₂r₁ : r₂ ≤ r₁ := by linarith
  set h₀ := r₁ / 4 with hh₀def
  have hh₀ : 0 < h₀ := by positivity
  have hh₀r : h₀ ≤ r₁ - r₂ := by linarith
  set S₂ := rrClosedPatch q₀ r₂
  set O₁ := rrPatch q₀ r₁
  set O₂ := rrPatch q₀ r₂
  have hS₂K₁ : S₂ ⊆ K₁ := rrClosedPatch_mono q₀ hr₂r₁
  have hO₁K₁ : O₁ ⊆ K₁ := rrPatch_subset_rrClosedPatch q₀ r₁
  have hO₂S₂ : O₂ ⊆ S₂ := rrPatch_subset_rrClosedPatch q₀ r₂
  have hO₂O₁ : O₂ ⊆ O₁ := rrPatch_mono q₀ hr₂r₁
  have hO₁ : IsOpen O₁ := isOpen_rrPatch q₀ r₁
  have hK₁nhds : ∀ q ∈ O₁, K₁ ∈ 𝓝 q := fun q hq => mem_of_superset (hO₁.mem_nhds hq) hO₁K₁
  have hS₂c := rb_convex_rrClosedPatch q₀ r₂
  have hS₂u : UniqueDiffOn ℝ S₂ := rb_uniqueDiffOn_rrClosedPatch d.hq₀ hr₂
  have hD₂ := rb_dist_le_rrClosedPatch (q₀ := q₀) hr₂
  have hD₁ := rb_dist_le_rrClosedPatch (q₀ := q₀) hr₁
  set β₁ : ℝ≥0 := min β (1 / 2)
  have hβ₁ : 0 < β₁ := lt_min d.hβ (by norm_num)
  have hβ₁1 : β₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hβ₁le : β₁ ≤ 1 := hβ₁1.le
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ≥0, HolderOnWith K' β₁ v K₁ :=
    ⟨_, (d.hhol.mono hK₁K).of_le (D := (2 * r₁).toNNReal) (fun x hx y hy => by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hD₁ x hx y hy)) (min_le_left _ _)⟩
  have hshift : ∀ q ∈ S₂, ∀ s : ℝ, |s| ≤ h₀ → q + s • e 1 ∈ K₁ := fun q hq s hs =>
    rb_shift_mem_closed hq (hs.trans hh₀r)
  have hshiftO : ∀ q ∈ O₂, ∀ s : ℝ, |s| ≤ h₀ → q + s • e 1 ∈ O₁ := fun q hq s hs =>
    rb_shift_mem_open hq (hs.trans hh₀r)
  have hψ₁ : ContDiffOn ℝ ∞ ψ K₁ := d.hψ.mono hK₁K
  set Λ : (ChartPlane →L[ℝ] ℝ) →L[ℝ] Covector := ContinuousLinearMap.pi
    ![ContinuousLinearMap.apply ℝ ℝ (e 0), ContinuousLinearMap.apply ℝ ℝ (e 1)]
  set Γ : ChartPlane → Covector := fun q => Λ (fderivWithin ℝ ψ K₁ q)
  have hΓs : ContDiffOn ℝ ∞ Γ K₁ := Λ.contDiff.comp_contDiffOn (hψ₁.fderivWithin hU₁ (by simp))
  set DΓ := fderivWithin ℝ Γ K₁
  have hDΓs : ContDiffOn ℝ ∞ DΓ K₁ := hΓs.fderivWithin hU₁ (by simp)
  have hΓD : ∀ z ∈ K₁, HasFDerivWithinAt Γ (DΓ z) K₁ z := fun z hz =>
    (hΓs.differentiableOn (by simp) z hz).hasFDerivWithinAt
  obtain ⟨LΓ, hLΓ⟩ := hΓs.exists_lipschitzOnWith (by simp) hK₁c hK₁k
  obtain ⟨LDΓ, hLDΓ⟩ := hDΓs.exists_lipschitzOnWith (by simp) hK₁c hK₁k
  obtain ⟨Lψ, hLψ⟩ := hψ₁.exists_lipschitzOnWith (by simp) hK₁c hK₁k
  have hψdiff : ∀ q ∈ O₁, DifferentiableAt ℝ ψ q ∧ chartDifferential ψ q = Γ q := by
    intro q hq
    refine ⟨(hψ₁.differentiableOn (by simp) q (hO₁K₁ hq)).differentiableAt (hK₁nhds q hq), ?_⟩
    funext i
    simp only [chartDifferential]
    rw [← fderivWithin_of_mem_nhds (hK₁nhds q hq)]
    fin_cases i <;> simp [Γ, Λ]
  obtain ⟨Mv, hMv⟩ := hK₁k.exists_bound_of_continuousOn (hvc.mono hK₁K)
  have hdu₁ : ∀ q ∈ O₁, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q :=
    fun q hq => d.hdu q (rrPatch_mono q₀ hr₁r hq)
  -- Step 3: the family of difference quotients.
  set wH : ℝ → ChartPlane → ℝ := fun h => rrDiffQuot u (e 1) h
  set gH : ℝ → ChartPlane → Covector := fun h q => h⁻¹ • (v (q + h • e 1) - v q)
  set aH : ℝ → ChartPlane → Covector →L[ℝ] Covector := fun h q =>
    ∫ t in (0 : ℝ)..1, Q (rrPath q (e 1) h (v q) (v (q + h • e 1)) t)
  set fH : ℝ → ChartPlane → Covector := fun h q =>
    ∫ t in (0 : ℝ)..1, Ψf (rrPath q (e 1) h (v q) (v (q + h • e 1)) t)
  set φH : ℝ → ChartPlane → ℝ := fun h => rrDiffQuot ψ (e 1) h
  set φgH : ℝ → ChartPlane → Covector := fun h q => h⁻¹ • (Γ (q + h • e 1) - Γ q)
  have habs : ∀ h : ℝ, 0 < h → h ≤ h₀ → |h| ≤ h₀ := fun h hh hle => by
    rw [abs_of_pos hh]; exact hle
  have hpathT : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ q ∈ S₂, ∀ t ∈ Icc (0 : ℝ) 1,
      rrPath q (e 1) h (v q) (v (q + h • e 1)) t ∈ T := by
    intro h hh hle q hq t ht
    refine ⟨hshift q hq (t * h) (rb_abs_mul_le ht hh hle), ?_⟩
    exact (convex_closedBall ξ₀ ρ) (ball_subset_closedBall (hvball q (hS₂K₁ hq)))
      (ball_subset_closedBall (hvball _ (hshift q hq h (habs h hh hle))))
      (by linarith [ht.2]) ht.1 (by ring)
  have hv0 : ∀ x ∈ S₂, ∀ y ∈ S₂, dist (v x) (v y) ≤ K' * dist x y ^ (β₁ : ℝ) :=
    fun x hx y hy => hK'.dist_le (hS₂K₁ hx) (hS₂K₁ hy)
  have hv1 : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ x ∈ S₂, ∀ y ∈ S₂,
      dist (v (x + h • e 1)) (v (y + h • e 1)) ≤ K' * dist x y ^ (β₁ : ℝ) := by
    intro h hh hle x hx y hy
    have := hK'.dist_le (hshift x hx h (habs h hh hle)) (hshift y hy h (habs h hh hle))
    rwa [dist_add_right] at this
  set D₂ : ℝ≥0 := (2 * r₂).toNNReal
  have hAb := fun h (hh : 0 < h) (hle : h ≤ h₀) =>
    rb_pathIntegral_holder hQL hQM hβ₁le hD₂ (hpathT h hh hle) hv0 (hv1 h hh hle)
  have hFb := fun h (hh : 0 < h) (hle : h ≤ h₀) =>
    rb_pathIntegral_holder hΨfL hΨfM hβ₁le hD₂ (hpathT h hh hle) hv0 (hv1 h hh hle)
  set cHa : ℝ≥0 := LDP * ‖ιr‖₊ * (D₂ ^ ((1 : ℝ) - β₁) + K')
  set cHf : ℝ≥0 := LDP * ‖z₁‖₊ * (D₂ ^ ((1 : ℝ) - β₁) + K')
  have hshiftS : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ z ∈ S₂, z + h • e 1 ∈ K₁ :=
    fun h hh hle z hz => hshift z hz h (habs h hh hle)
  obtain ⟨cHφ, hcHφ⟩ : ∃ c : ℝ≥0, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      HolderOnWith c β₁ (φgH h) S₂ :=
    ⟨_, fun h hh hle => RBHolderC.holderOnWith_of_lipschitz hD₂ hβ₁le fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm]
      exact rb_diffQuot_lipschitz hS₂c hΓD hLDΓ hh hS₂K₁ (hshiftS h hh hle) hx hy⟩
  set Lam : ℝ := max (MDP * ‖ιr‖) cHa
  set Mr : ℝ := max (max (MDP * ‖z₁‖) cHf) (max (max (Lψ : ℝ) LΓ) (max (cHφ : ℝ)
    (max (Lψ : ℝ) (‖rbLin‖ * Mv))))
  set M : ℝ≥0 := Mr.toNNReal
  have hMr : Mr ≤ M := Real.le_coe_toNNReal Mr
  obtain ⟨C, hC⟩ := hG1 β₁ hβ₁ hβ₁1 lam Lam r₂ hlam hr₂
  have hstep : ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (∀ q ∈ rrClosedPatch q₀ (r₂ / 2), ‖gH h q‖ ≤ C * M) ∧
      HolderOnWith (C * M).toNNReal β₁ (gH h) (rrClosedPatch q₀ (r₂ / 2)) ∧
      (∀ q ∈ O₂, DifferentiableAt ℝ (wH h) q ∧ chartDifferential (wH h) q = gH h q) := by
    intro h hh hle
    have hah := habs h hh hle
    have hgrad : ∀ q ∈ O₂, DifferentiableAt ℝ (wH h) q ∧ chartDifferential (wH h) q = gH h q :=
      fun q hq => rr_diffQuot_chartDifferential hdu₁ (e 1) h (hO₂O₁ hq) (hshiftO q hq h hah)
    have hMle : ∀ {x : ℝ}, x ≤ Mr → x ≤ M := fun hx => hx.trans hMr
    have hφb : ∀ q ∈ S₂, |φH h q| ≤ Lψ := fun q hq => by
      have := rb_diffQuot_bound hLψ hh (hS₂K₁ hq) (hshiftS h hh hle q hq)
      simpa [φH, rrDiffQuot, smul_eq_mul, Real.norm_eq_abs] using this
    have hface : ∀ q ∈ S₂, q 0 = 0 → wH h q = φH h q := fun q hq hq0 => by
      simp only [wH, φH, rrDiffQuot]
      rw [d.hface _ (hK₁K (hshiftS h hh hle q hq)) (by rw [rb_shift_coord]; exact hq0),
        d.hface q (hK₁K (hS₂K₁ hq)) hq0]
    have hout := hC q₀ (aH h) (fH h) (gH h) (φgH h) (wH h) (φH h) M
      ((h⁻¹).toNNReal * (2 * K')) d.hq₀
      (fun q hq η => rb_pathIntegral_coercive hQc hcoer (continuous_rrPath _ _ _ _ _)
        (hpathT h hh hle q hq) η)
      (fun q hq => ((hAb h hh hle).1 q hq).trans (le_max_left _ _))
      ((hAb h hh hle).2.mono_const (by
        rw [← Real.toNNReal_coe (r := cHa)]
        exact Real.toNNReal_le_toNNReal (le_max_right _ _)))
      (fun q hq => ((hFb h hh hle).1 q hq).trans (hMle (le_max_of_le_left (le_max_left _ _))))
      ((hFb h hh hle).2.mono_const (by
        rw [← NNReal.coe_le_coe]
        exact hMle (le_max_of_le_left (le_max_right _ _))))
      (by
        refine continuousOn_const.mul (((d.hψ.continuousOn.mono hK₁K).comp
          (continuousOn_id.add continuousOn_const) (hshiftS h hh hle)).sub
          ((d.hψ.continuousOn.mono hK₁K).mono hS₂K₁)))
      (fun q hq => rr_diffQuot_chartDifferential hψdiff (e 1) h (hO₂O₁ hq) (hshiftO q hq h hah))
      (fun q hq => ⟨(hφb q hq).trans (hMle (le_max_of_le_right (le_max_of_le_left
          (le_max_left _ _)))),
        (rb_diffQuot_bound hLΓ hh (hS₂K₁ hq) (hshiftS h hh hle q hq)).trans
          (hMle (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))))⟩)
      ((hcHφ h hh hle).mono_const (by
        rw [← NNReal.coe_le_coe]
        exact hMle (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
      (by
        refine continuousOn_const.mul (((d.hu.mono hK₁K).comp
          (continuousOn_id.add continuousOn_const) (hshiftS h hh hle)).sub
          ((d.hu.mono hK₁K).mono hS₂K₁)))
      (fun q hq => by
        have hq2 : 0 ≤ q 0 := hq.2
        rcases hq2.eq_or_lt with h0 | hpos
        · rw [hface q hq h0.symm]
          exact (hφb q hq).trans (hMle (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_left _ _)))))
        · have hq1 : dist q q₀ ≤ r₂ := hq.1
          have hqO : q ∈ O₁ := ⟨by rw [mem_ball]; linarith, hpos⟩
          have hqhO : q + h • e 1 ∈ O₁ := by
            refine ⟨?_, by show 0 < (q + h • e 1) 0; rw [rb_shift_coord]; exact hpos⟩
            have h1 := dist_triangle (q + h • e 1) q q₀
            rw [rb_dist_shift, abs_of_pos hh] at h1
            rw [mem_ball]
            linarith
          have hmv := (rb_convex_rrPatch q₀ r₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := u) (f' := fun z => fderiv ℝ u z) (C := ‖rbLin‖ * Mv)
            (fun z hz => (hdu₁ z hz).1.hasFDerivAt.hasFDerivWithinAt)
            (fun z hz => by
              rw [rb_fderiv_eq_rbLin, (hdu₁ z hz).2]
              exact (rbLin.le_opNorm _).trans (by gcongr; exact hMv z (hO₁K₁ hz))) hqO hqhO
          rw [add_sub_cancel_left, norm_smul, rb_norm_basis, mul_one, Real.norm_of_nonneg hh.le,
            Real.norm_eq_abs] at hmv
          simp only [wH, rrDiffQuot]
          rw [abs_mul, abs_inv, abs_of_pos hh]
          refine hMle (le_trans ?_ (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_right _ _)))))
          calc h⁻¹ * |u (q + h • e 1) - u q| ≤ h⁻¹ * (‖rbLin‖ * Mv * h) := by gcongr
            _ = ‖rbLin‖ * Mv := by field_simp)
      (fun q hq => hgrad q hq)
      (HolderOnWith.of_dist_le fun x hx y hy => by
        simp only [gH]
        rw [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
        have h1 := hv1 h hh hle x hx y hy
        have h2 := hv0 x hx y hy
        have h3 := dist_sub_sub_le (v (x + h • e 1)) (v x) (v (y + h • e 1)) (v y)
        push_cast
        rw [Real.coe_toNNReal _ (by positivity)]
        calc h⁻¹ * dist (v (x + h • e 1) - v x) (v (y + h • e 1) - v y)
            ≤ h⁻¹ * (K' * dist x y ^ (β₁ : ℝ) + K' * dist x y ^ (β₁ : ℝ)) := by
              gcongr; linarith
          _ = h⁻¹ * (2 * K') * dist x y ^ (β₁ : ℝ) := by ring)
      hface
      (fun χ hχ hχs => by
        have hχc : HasCompactSupport χ := (isCompact_closedBall q₀ r₂).of_isClosed_subset
          (isClosed_tsupport χ) (hχs.trans fun x hx => ball_subset_closedBall hx.1)
        have hW₀ : IsOpen (O₁ ×ˢ ball ξ₀ ρ) := hO₁.prod isOpen_ball
        have hpath0 : ∀ q ∈ tsupport χ, ∀ t ∈ Icc (0 : ℝ) 1,
            rrPath q (e 1) h (v q) (v (q + h • e 1)) t ∈ O₁ ×ˢ ball ξ₀ ρ := by
          intro q hq t ht
          refine ⟨hshiftO q (hχs hq) (t * h) (rb_abs_mul_le ht hh hle), ?_⟩
          exact (convex_ball ξ₀ ρ) (hvball q (hO₁K₁ (hO₂O₁ (hχs hq))))
            (hvball _ (hO₁K₁ (hshiftO q (hχs hq) h hah))) (by linarith [ht.2]) ht.1 (by ring)
        have hW : IsOpen (O₁ ×ˢ ball ξ₀ ε) := hO₁.prod isOpen_ball
        have hPW : ContDiffOn ℝ 1 Pt (O₁ ×ˢ ball ξ₀ ε) :=
          (d.hP.mono (prod_mono (hO₁K₁.trans hK₁K) hεU)).of_le (by simp)
        have hd₁ := d.mono hr₁ hr₁r
        have hdq := rr_differenceQuotient_weak hW hPW hdu₁ ((hvc.mono hK₁K).mono hO₁K₁)
          (fun φ hφ _ hφs => hd₁.hweak φ hφ hφs) (e 1) hh.ne' χ hχ hχc (hχs.trans hO₂O₁)
          (fun q hq => hshiftO q (hχs hq) h hah)
          (fun q hq t ht => ⟨(hpath0 q hq t ht).1, ball_subset_ball hρε.le (hpath0 q hq t ht).2⟩)
        have hpt : ∀ q, fderiv ℝ χ q (WithLp.toLp 2 (aH h q (gH h q) + fH h q)) =
            fderiv ℝ χ q (WithLp.toLp 2
              (rrPathB P q (e 1) h (v q) (v (q + h • e 1))
                (chartDifferential (rrDiffQuot u (e 1) h) q) +
                rrPathF P q (e 1) h (v q) (v (q + h • e 1)))) := by
          intro q
          by_cases hq : q ∈ tsupport χ
          · rw [(hdq.1 q hq).2]
            have hfd : ∀ t ∈ uIcc (0 : ℝ) 1, fderiv ℝ Pt (rrPath q (e 1) h (v q) (v (q + h • e 1)) t) =
                DP (rrPath q (e 1) h (v q) (v (q + h • e 1)) t) := fun t ht => by
              rw [uIcc_of_le zero_le_one] at ht
              exact (fderivWithin_of_mem_nhds (mem_of_superset (hW₀.mem_nhds (hpath0 q hq t ht))
                (prod_mono hO₁K₁ ball_subset_closedBall))).symm
            have hB : rrPathB P q (e 1) h (v q) (v (q + h • e 1)) = aH h q := by
              unfold rrPathB
              exact intervalIntegral.integral_congr fun t ht => by
                simp only [Q]
                rw [← hfd t ht]
            have hF : rrPathF P q (e 1) h (v q) (v (q + h • e 1)) = fH h q := by
              unfold rrPathF
              exact intervalIntegral.integral_congr fun t ht => by
                simp only [Ψf]
                rw [← hfd t ht]
            rw [hB, hF]
          · simp [fderiv_of_notMem_tsupport ℝ hq]
        have hzero : ∀ q, q ∉ tsupport χ →
            fderiv ℝ χ q (WithLp.toLp 2 (aH h q (gH h q) + fH h q)) = 0 := fun q hq => by
          simp [fderiv_of_notMem_tsupport ℝ hq]
        calc (∫ q in O₂, fderiv ℝ χ q (WithLp.toLp 2 (aH h q (gH h q) + fH h q)))
            = ∫ q, fderiv ℝ χ q (WithLp.toLp 2 (aH h q (gH h q) + fH h q)) :=
              setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq =>
                hzero q fun h' => hq (hχs h')
          _ = ∫ q, fderiv ℝ χ q (WithLp.toLp 2
              (rrPathB P q (e 1) h (v q) (v (q + h • e 1))
                (chartDifferential (rrDiffQuot u (e 1) h) q) +
                rrPathF P q (e 1) h (v q) (v (q + h • e 1)))) :=
              integral_congr_ae (Eventually.of_forall hpt)
          _ = ∫ q in O₁, fderiv ℝ χ q (WithLp.toLp 2
              (rrPathB P q (e 1) h (v q) (v (q + h • e 1))
                (chartDifferential (rrDiffQuot u (e 1) h) q) +
                rrPathF P q (e 1) h (v q) (v (q + h • e 1)))) :=
              (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
                rw [← hpt]; exact hzero q fun h' => hq (hO₂O₁ (hχs h'))).symm
          _ = 0 := hdq.2)
    exact ⟨hout.1, hout.2, hgrad⟩
  -- Step 4: the limit `h → 0`.
  set hn : ℕ → ℝ := fun n => h₀ / ((n : ℝ) + 2)
  have hnpos : ∀ n, 0 < hn n := fun n => by positivity
  have hnle : ∀ n, hn n ≤ h₀ := fun n => by
    simp only [hn]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hntend : Tendsto hn atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hnpos n).ne'⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  set r₃ := r₂ / 2
  have hr₃ : 0 < r₃ := by positivity
  have hr₃r₂ : r₃ ≤ r₂ := by rw [show r₃ = r₂ / 2 from rfl]; linarith
  have hr₃r : r₃ ≤ r := hr₃r₂.trans (hr₂r₁.trans hr₁r)
  have hO₃O₂ : rrPatch q₀ r₃ ⊆ O₂ := rrPatch_mono q₀ hr₃r₂
  have hS₃K : rrClosedPatch q₀ r₃ ⊆ rrClosedPatch q₀ r := rrClosedPatch_mono q₀ hr₃r
  have hlimit := rb_gradient_limit (q₀ := q₀) (r := r₃) d.hq₀ hr₃ hβ₁ (w := fun q => v q 1)
    ((continuous_apply 1).comp_continuousOn (hvc.mono hS₃K))
    (wn := fun n => wH (hn n)) (gn := fun n => gH (hn n)) (A := (C * M).toNNReal)
    (fun n q hq => by
      obtain ⟨hd, hg⟩ := (hstep (hn n) (hnpos n) (hnle n)).2.2 q (hO₃O₂ hq)
      rw [← hg, ← rb_fderiv_eq_rbLin]
      exact hd.hasFDerivAt)
    (fun n q hq => ((hstep (hn n) (hnpos n) (hnle n)).1 q hq).trans (Real.le_coe_toNNReal _))
    (fun n => (hstep (hn n) (hnpos n) (hnle n)).2.1)
    (fun q hq => by
      have hq1 : q ∈ O₁ := hO₂O₁ (hO₃O₂ hq)
      have hl : HasDerivAt (fun t : ℝ => u (q + t • e 1)) (v q 1) 0 := by
        have hline : HasDerivAt (fun t : ℝ => q + t • e 1) (e 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add q
        have h1 := (hdu₁ q hq1).1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
        rw [rb_fderiv_basis_eq (hdu₁ q hq1).2] at h1
        exact h1
      have := hl.tendsto_slope_zero.comp hntend
      refine this.congr fun n => ?_
      simp [wH, rrDiffQuot, smul_eq_mul])
  exact ⟨β₁, r₃, hβ₁, hβ₁1, hr₃, hr₃r, hlimit⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_diffQuot_lipschitz
#print axioms PLaplaceGenus.rb_diffQuot_bound
#print axioms PLaplaceGenus.reconstructionTangentialStep_of_schauder
