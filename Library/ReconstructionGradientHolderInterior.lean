import ReconstructionGradientHolderCallers

/-!
# The normal step away from the face, and the face-only remainder

At an interior centre (`r < q₀ 0`, so the closed patch does not meet the face) the normal
direction `e 0` is as good as the tangential one: the difference quotients of `u` in the
direction `e 0` solve the same linear divergence-form equation, and the linear `C^α` premise
(with no face points) bounds them uniformly. `rgh_normalComponent_interior` is the tangential
proof of `ReconstructionGradientHolderTangential` in the direction `e 0`.

So the normal step is only needed at face centres: `ReconstructionFaceNormalHolderStep` is
`ReconstructionNormalHolderStep` restricted to `q₀ 0 = 0`.
`reconstructionQuasilinearChartGradientHolderPremise_of_flatHolder_face` proves the abstract
gradient Hölder premise from the linear `C^α` premise and the face normal step, and
`reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_face` the planar `p`-specific
premise; the callers of Theorems 1.1, 1.6 and 11.5 follow as in
`ReconstructionGradientHolderCallers`.
-/

noncomputable section

open Set Filter Metric MeasureTheory Matrix
open scoped NNReal ContDiff Topology Interval

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem rgh_coord_ge {q₀ q : ChartPlane} {r : ℝ} (hq : q ∈ rrClosedPatch q₀ r) :
    q₀ 0 - r ≤ q 0 := by
  have h1 : dist (q 0) (q₀ 0) ≤ dist q q₀ := PiLp.dist_apply_le q q₀ 0
  have h2 : dist q q₀ ≤ r := hq.1
  rw [Real.dist_eq] at h1
  linarith [neg_abs_le (q 0 - q₀ 0)]

theorem rgh_closedPatch_pos {q₀ q : ChartPlane} {r : ℝ} (hint : r < q₀ 0)
    (hq : q ∈ rrClosedPatch q₀ r) : 0 < q 0 := by
  linarith [rgh_coord_ge hq]

theorem rgh_dist_shift0 (q : ChartPlane) (s : ℝ) : dist (q + s • e 0) q = |s| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, rb_norm_basis, mul_one, Real.norm_eq_abs]

theorem rgh_shift0_coord (q : ChartPlane) (s : ℝ) : (q + s • e 0) 0 = q 0 + s := by
  simp [EuclideanSpace.basisFun_apply]

theorem rgh_shift0_pos {q₀ q : ChartPlane} {r₁ r₂ s : ℝ} (hint : r₁ < q₀ 0)
    (hq : q ∈ rrClosedPatch q₀ r₂) (hs : |s| ≤ r₁ - r₂) : 0 < (q + s • e 0) 0 := by
  rw [rgh_shift0_coord]
  have := rgh_coord_ge hq
  linarith [neg_abs_le s]

theorem rgh_shift0_mem_closed {q₀ q : ChartPlane} {r₁ r₂ s : ℝ} (hint : r₁ < q₀ 0)
    (hq : q ∈ rrClosedPatch q₀ r₂) (hs : |s| ≤ r₁ - r₂) : q + s • e 0 ∈ rrClosedPatch q₀ r₁ := by
  refine ⟨?_, (rgh_shift0_pos hint hq hs).le⟩
  have h1 := dist_triangle (q + s • e 0) q q₀
  rw [rgh_dist_shift0] at h1
  have h2 : dist q q₀ ≤ r₂ := hq.1
  rw [mem_closedBall]
  linarith

theorem rgh_shift0_mem_open {q₀ q : ChartPlane} {r₁ r₂ s : ℝ} (hint : r₁ < q₀ 0)
    (hq : q ∈ rrPatch q₀ r₂) (hs : |s| ≤ r₁ - r₂) : q + s • e 0 ∈ rrPatch q₀ r₁ := by
  refine ⟨?_, rgh_shift0_pos hint (rrPatch_subset_rrClosedPatch q₀ r₂ hq) hs⟩
  have h1 := dist_triangle (q + s • e 0) q q₀
  rw [rgh_dist_shift0] at h1
  have h2 : dist q q₀ < r₂ := hq.1
  rw [mem_ball]
  linarith

/-- `rb_diffQuot_lipschitz` in the direction `e 0`. -/
theorem rgh_diffQuot0_lipschitz {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S K₁ : Set ChartPlane} (hSc : Convex ℝ S) {Γ : ChartPlane → X}
    {DΓ : ChartPlane → ChartPlane →L[ℝ] X} {L : ℝ≥0}
    (hΓ : ∀ z ∈ K₁, HasFDerivWithinAt Γ (DΓ z) K₁ z) (hDΓ : LipschitzOnWith L DΓ K₁)
    {h : ℝ} (hh : 0 < h) (hS : S ⊆ K₁) (hSh : ∀ z ∈ S, z + h • e 0 ∈ K₁)
    {x y : ChartPlane} (hx : x ∈ S) (hy : y ∈ S) :
    ‖h⁻¹ • (Γ (x + h • e 0) - Γ x) - h⁻¹ • (Γ (y + h • e 0) - Γ y)‖ ≤ L * ‖x - y‖ := by
  have hF : ∀ z ∈ S, HasFDerivWithinAt (fun z => Γ (z + h • e 0) - Γ z)
      (DΓ (z + h • e 0) - DΓ z) S z := by
    intro z hz
    have h1 : HasFDerivWithinAt (fun z => Γ (z + h • e 0)) (DΓ (z + h • e 0)) S z := by
      have htr : HasFDerivWithinAt (fun z : ChartPlane => z + h • e 0)
          (ContinuousLinearMap.id ℝ ChartPlane) S z :=
        ((hasFDerivAt_id z).add_const (h • e 0)).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (Γ ∘ fun z : ChartPlane => z + h • e 0)
          ((DΓ (z + h • e 0)).comp (ContinuousLinearMap.id ℝ ChartPlane)) S z :=
        HasFDerivWithinAt.comp z (hΓ (z + h • e 0) (hSh z hz)) htr (fun w hw => hSh w hw)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    exact h1.sub ((hΓ z (hS hz)).mono hS)
  have hb : ∀ z ∈ S, ‖DΓ (z + h • e 0) - DΓ z‖ ≤ L * h := fun z hz => by
    rw [← dist_eq_norm]
    refine (hDΓ.dist_le_mul _ (hSh z hz) _ (hS hz)).trans ?_
    rw [rgh_dist_shift0, abs_of_pos hh]
  have hmv := hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hb hy hx
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  calc h⁻¹ * ‖Γ (x + h • e 0) - Γ x - (Γ (y + h • e 0) - Γ y)‖ ≤ h⁻¹ * (L * h * ‖x - y‖) := by
        gcongr
    _ = L * ‖x - y‖ := by field_simp

/-- `rb_diffQuot_bound` in the direction `e 0`. -/
theorem rgh_diffQuot0_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K₁ : Set ChartPlane} {Γ : ChartPlane → X} {L : ℝ≥0} (hΓ : LipschitzOnWith L Γ K₁)
    {h : ℝ} (hh : 0 < h) {x : ChartPlane} (hx : x ∈ K₁) (hxh : x + h • e 0 ∈ K₁) :
    ‖h⁻¹ • (Γ (x + h • e 0) - Γ x)‖ ≤ L := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le, ← dist_eq_norm]
  calc h⁻¹ * dist (Γ (x + h • e 0)) (Γ x) ≤ h⁻¹ * (L * dist (x + h • e 0) x) := by
        gcongr
        exact hΓ.dist_le_mul _ hxh _ hx
    _ = L := by rw [rgh_dist_shift0, abs_of_pos hh]; field_simp

/-- **The normal component at an interior centre** from the linear `C^α` premise: the tangential
proof in the direction `e 0`. -/
theorem rgh_normalComponent_interior (hLH : ReconstructionFlatDivergenceHolderPremise)
    {P : ChartPlane → Covector → Covector} {U : Set Covector} {u ψ : ChartPlane → ℝ}
    {v : ChartPlane → Covector} {q₀ : ChartPlane} {r : ℝ}
    (d : RGHData P U u ψ v q₀ r) (hint : r < q₀ 0) :
    ∃ r' : ℝ, ∃ γ Kt : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < γ ∧
      HolderOnWith Kt γ (fun q => v q 0) (rrClosedPatch q₀ r') := by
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
  have hint₁ : r₁ < q₀ 0 := lt_of_le_of_lt hr₁r hint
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
  -- bounds on `DP`
  obtain ⟨MDP, hMDP⟩ := hTk.exists_bound_of_continuousOn hDP.continuousOn
  obtain ⟨LDP, hLDP⟩ := hDP.exists_lipschitzOnWith (by simp) hTc hTk
  set ιr := ContinuousLinearMap.inr ℝ ChartPlane Covector
  set z₁ : ChartPlane × Covector := (e 0, 0)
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
  have hS₂pos : ∀ q ∈ S₂, 0 < q 0 := fun q hq =>
    rgh_closedPatch_pos hint₁ (rrClosedPatch_mono q₀ hr₂r₁ hq)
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
  -- uniform continuity of `v` on `K₁`, and the modulus `δv`
  have huc := Metric.uniformContinuousOn_iff.1
    (hK₁k.uniformContinuousOn_of_continuous (d.hvc.mono hK₁K))
  set δv : ℝ → ℝ := fun ε => if hε : 0 < ε then Classical.choose (huc ε hε) else 0
    with hδvdef
  have hδv : ∀ ε : ℝ, 0 < ε → 0 < δv ε ∧
      ∀ x ∈ K₁, ∀ y ∈ K₁, dist x y < δv ε → dist (v x) (v y) < ε := by
    intro ε hε
    simp only [hδvdef, hε, ↓reduceDIte]
    exact Classical.choose_spec (huc ε hε)
  have hshift : ∀ q ∈ S₂, ∀ s : ℝ, |s| ≤ h₀ → q + s • e 0 ∈ K₁ := fun q hq s hs =>
    rgh_shift0_mem_closed hint₁ hq (hs.trans hh₀r)
  have hshiftO : ∀ q ∈ O₂, ∀ s : ℝ, |s| ≤ h₀ → q + s • e 0 ∈ O₁ := fun q hq s hs =>
    rgh_shift0_mem_open hint₁ hq (hs.trans hh₀r)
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
  set wH : ℝ → ChartPlane → ℝ := fun h => rrDiffQuot u (e 0) h
  set gH : ℝ → ChartPlane → Covector := fun h q => h⁻¹ • (v (q + h • e 0) - v q)
  set aH : ℝ → ChartPlane → Covector →L[ℝ] Covector := fun h q =>
    ∫ t in (0 : ℝ)..1, Q (rrPath q (e 0) h (v q) (v (q + h • e 0)) t)
  set fH : ℝ → ChartPlane → Covector := fun h q =>
    ∫ t in (0 : ℝ)..1, Ψf (rrPath q (e 0) h (v q) (v (q + h • e 0)) t)
  set φH : ℝ → ChartPlane → ℝ := fun h => rrDiffQuot ψ (e 0) h
  set φgH : ℝ → ChartPlane → Covector := fun h q => h⁻¹ • (Γ (q + h • e 0) - Γ q)
  have habs : ∀ h : ℝ, 0 < h → h ≤ h₀ → |h| ≤ h₀ := fun h hh hle => by
    rw [abs_of_pos hh]; exact hle
  have hpathT : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ q ∈ S₂, ∀ t ∈ Icc (0 : ℝ) 1,
      rrPath q (e 0) h (v q) (v (q + h • e 0)) t ∈ T := by
    intro h hh hle q hq t ht
    refine ⟨hshift q hq (t * h) (rb_abs_mul_le ht hh hle), ?_⟩
    exact (convex_closedBall ξ₀ ρ) (ball_subset_closedBall (hvball q (hS₂K₁ hq)))
      (ball_subset_closedBall (hvball _ (hshift q hq h (habs h hh hle))))
      (by linarith [ht.2]) ht.1 (by ring)
  have hshiftS : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ z ∈ S₂, z + h • e 0 ∈ K₁ :=
    fun h hh hle z hz => hshift z hz h (habs h hh hle)
  -- the modulus of the path averages, uniform in `h`
  set δP : ℝ≥0 → ℝ → ℝ := fun L ε => min (δv (ε / (2 * (L + 1)))) (ε / (2 * (L + 1)))
  have hδPpos : ∀ L : ℝ≥0, ∀ ε : ℝ, 0 < ε → 0 < δP L ε := fun L ε hε =>
    lt_min (hδv _ (by positivity)).1 (by positivity)
  have hmod : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Ψ : ChartPlane × Covector → X) (L : ℝ≥0), LipschitzOnWith L Ψ T →
      ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ ε : ℝ, 0 < ε → ∀ x ∈ S₂, ∀ y ∈ S₂, dist x y < δP L ε →
      dist (∫ t in (0 : ℝ)..1, Ψ (rrPath x (e 0) h (v x) (v (x + h • e 0)) t))
        (∫ t in (0 : ℝ)..1, Ψ (rrPath y (e 0) h (v y) (v (y + h • e 0)) t)) ≤ ε := by
    intro X _ _ _ Ψ L hΨ h hh hle ε hε x hx y hy hxy
    set ε' := ε / (2 * (L + 1)) with hε'
    have hε'pos : 0 < ε' := by positivity
    have hxy1 : dist x y < δv ε' := lt_of_lt_of_le hxy (min_le_left _ _)
    have hxy2 : dist x y < ε' := lt_of_lt_of_le hxy (min_le_right _ _)
    have h0 : dist (v x) (v y) ≤ ε' := ((hδv ε' hε'pos).2 x (hS₂K₁ hx) y (hS₂K₁ hy) hxy1).le
    have h1 : dist (v (x + h • e 0)) (v (y + h • e 0)) ≤ ε' := by
      refine ((hδv ε' hε'pos).2 _ (hshiftS h hh hle x hx) _ (hshiftS h hh hle y hy) ?_).le
      rwa [dist_add_right]
    refine (rgh_pathIntegral_dist hΨ (hpathT h hh hle) hx hy h0 h1).trans ?_
    have hL : (0 : ℝ) ≤ L := L.coe_nonneg
    calc (L : ℝ) * (dist x y + ε') ≤ L * (2 * ε') := by gcongr; linarith
      _ = L / (L + 1) * ε := by rw [hε']; field_simp
      _ ≤ 1 * ε := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = ε := one_mul ε
  have hφL : ∀ h : ℝ, 0 < h → h ≤ h₀ → LipschitzOnWith LDΓ (φgH h) S₂ := fun h hh hle =>
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm]
      exact rgh_diffQuot0_lipschitz hS₂c hΓD hLDΓ hh hS₂K₁ (hshiftS h hh hle) hx hy
  set Lam : ℝ := MDP * ‖ιr‖
  set Mr : ℝ := max (MDP * ‖z₁‖) (max (max (Lψ : ℝ) LΓ) (max (LDΓ : ℝ)
    (max (Lψ : ℝ) (‖rbLin‖ * Mv))))
  set M : ℝ≥0 := Mr.toNNReal
  have hMr : Mr ≤ M := Real.le_coe_toNNReal Mr
  have hLDΓM : LDΓ ≤ M := by
    rw [← NNReal.coe_le_coe]
    exact (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hMr
  obtain ⟨α, hα, C, hC⟩ := hLH lam Lam r₂ (δP (LDP * ‖ιr‖₊)) hlam hr₂
    (hδPpos (LDP * ‖ιr‖₊))
  have hstep : ∀ h : ℝ, 0 < h → h ≤ h₀ →
      HolderOnWith (C * M).toNNReal α (wH h) (rrClosedPatch q₀ (r₂ / 2)) := by
    intro h hh hle
    have hah := habs h hh hle
    have hgrad : ∀ q ∈ O₂, DifferentiableAt ℝ (wH h) q ∧ chartDifferential (wH h) q = gH h q :=
      fun q hq => rr_diffQuot_chartDifferential hdu₁ (e 0) h (hO₂O₁ hq) (hshiftO q hq h hah)
    have hMle : ∀ {x : ℝ}, x ≤ Mr → x ≤ M := fun hx => hx.trans hMr
    have hφb : ∀ q ∈ S₂, |φH h q| ≤ Lψ := fun q hq => by
      have := rgh_diffQuot0_bound hLψ hh (hS₂K₁ hq) (hshiftS h hh hle q hq)
      simpa [φH, rrDiffQuot, smul_eq_mul, Real.norm_eq_abs] using this
    have hface : ∀ q ∈ S₂, q 0 = 0 → wH h q = φH h q := fun q hq hq0 =>
      absurd hq0 (hS₂pos q hq).ne'
    have hfHb : ∀ q ∈ S₂, ‖fH h q‖ ≤ MDP * ‖z₁‖ := fun q hq => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := MDP * ‖z₁‖) (f := fun t => Ψf (rrPath q (e 0) h (v q) (v (q + h • e 0)) t))
        fun t ht => hΨfM _ (hpathT h hh hle q hq t (by
          rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
      rw [sub_zero, abs_one, mul_one] at this
      exact this
    have haHb : ∀ q ∈ S₂, ‖aH h q‖ ≤ Lam := fun q hq => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := MDP * ‖ιr‖) (f := fun t => Q (rrPath q (e 0) h (v q) (v (q + h • e 0)) t))
        fun t ht => hQM _ (hpathT h hh hle q hq t (by
          rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
      rw [sub_zero, abs_one, mul_one] at this
      exact this
    have hgc : ContinuousOn (gH h) S₂ := by
      have hsh : ContinuousOn (fun q : ChartPlane => q + h • e 0) S₂ :=
        continuousOn_id.add continuousOn_const
      have h1 : ContinuousOn (fun q => v (q + h • e 0)) S₂ :=
        ContinuousOn.comp (g := v) (hvc.mono hK₁K) hsh (hshiftS h hh hle)
      have h2 : ContinuousOn (fun q => v (q + h • e 0) - v q) S₂ :=
        h1.sub ((hvc.mono hK₁K).mono hS₂K₁)
      exact h2.const_smul h⁻¹
    have hout := hC q₀ (aH h) (fH h) (gH h) (φgH h) (wH h) (φH h) M d.hq₀
      (fun q hq η => rb_pathIntegral_coercive hQc hcoer (continuous_rrPath _ _ _ _ _)
        (hpathT h hh hle q hq) η)
      haHb
      (fun ε hε x hx y hy hxy => hmod Q _ hQL h hh hle ε hε x hx y hy hxy)
      (rgh_continuousOn_of_modulus fun ε hε =>
        ⟨δP (LDP * ‖z₁‖₊) ε, hδPpos _ ε hε, fun x hx y hy hxy =>
          hmod Ψf _ hΨfL h hh hle ε hε x hx y hy hxy⟩)
      (fun q hq => (hfHb q hq).trans (hMle (le_max_left _ _)))
      (by
        refine continuousOn_const.mul (((d.hψ.continuousOn.mono hK₁K).comp
          (continuousOn_id.add continuousOn_const) (hshiftS h hh hle)).sub
          ((d.hψ.continuousOn.mono hK₁K).mono hS₂K₁)))
      (fun q hq => rr_diffQuot_chartDifferential hψdiff (e 0) h (hO₂O₁ hq) (hshiftO q hq h hah))
      (fun q hq => ⟨(hφb q hq).trans (hMle (le_max_of_le_right (le_max_of_le_left
          (le_max_left _ _)))),
        (rgh_diffQuot0_bound hLΓ hh (hS₂K₁ hq) (hshiftS h hh hle q hq)).trans
          (hMle (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))))⟩)
      ((hφL h hh hle).weaken hLDΓM)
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
          have hqhO : q + h • e 0 ∈ O₁ := by
            refine ⟨?_, rgh_shift0_pos hint₁ hq ((habs h hh hle).trans hh₀r)⟩
            have h1 := dist_triangle (q + h • e 0) q q₀
            rw [rgh_dist_shift0, abs_of_pos hh] at h1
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
          calc h⁻¹ * |u (q + h • e 0) - u q| ≤ h⁻¹ * (‖rbLin‖ * Mv * h) := by gcongr
            _ = ‖rbLin‖ * Mv := by field_simp)
      (fun q hq => hgrad q hq)
      hgc
      hface
      (fun χ hχ hχs => by
        have hχc : HasCompactSupport χ := (isCompact_closedBall q₀ r₂).of_isClosed_subset
          (isClosed_tsupport χ) (hχs.trans fun x hx => ball_subset_closedBall hx.1)
        have hW₀ : IsOpen (O₁ ×ˢ ball ξ₀ ρ) := hO₁.prod isOpen_ball
        have hpath0 : ∀ q ∈ tsupport χ, ∀ t ∈ Icc (0 : ℝ) 1,
            rrPath q (e 0) h (v q) (v (q + h • e 0)) t ∈ O₁ ×ˢ ball ξ₀ ρ := by
          intro q hq t ht
          refine ⟨hshiftO q (hχs hq) (t * h) (rb_abs_mul_le ht hh hle), ?_⟩
          exact (convex_ball ξ₀ ρ) (hvball q (hO₁K₁ (hO₂O₁ (hχs hq))))
            (hvball _ (hO₁K₁ (hshiftO q (hχs hq) h hah))) (by linarith [ht.2]) ht.1 (by ring)
        have hW : IsOpen (O₁ ×ˢ ball ξ₀ ε) := hO₁.prod isOpen_ball
        have hPW : ContDiffOn ℝ 1 Pt (O₁ ×ˢ ball ξ₀ ε) :=
          (d.hP.mono (prod_mono (hO₁K₁.trans hK₁K) hεU)).of_le (by simp)
        have hd₁ := d.mono hr₁ hr₁r
        have hdq := rr_differenceQuotient_weak hW hPW hdu₁ ((hvc.mono hK₁K).mono hO₁K₁)
          (fun φ hφ _ hφs => hd₁.hweak φ hφ hφs) (e 0) hh.ne' χ hχ hχc (hχs.trans hO₂O₁)
          (fun q hq => hshiftO q (hχs hq) h hah)
          (fun q hq t ht => ⟨(hpath0 q hq t ht).1, ball_subset_ball hρε.le (hpath0 q hq t ht).2⟩)
        have hpt : ∀ q, fderiv ℝ χ q (WithLp.toLp 2 (aH h q (gH h q) + fH h q)) =
            fderiv ℝ χ q (WithLp.toLp 2
              (rrPathB P q (e 0) h (v q) (v (q + h • e 0))
                (chartDifferential (rrDiffQuot u (e 0) h) q) +
                rrPathF P q (e 0) h (v q) (v (q + h • e 0)))) := by
          intro q
          by_cases hq : q ∈ tsupport χ
          · rw [(hdq.1 q hq).2]
            have hfd : ∀ t ∈ uIcc (0 : ℝ) 1, fderiv ℝ Pt (rrPath q (e 0) h (v q) (v (q + h • e 0)) t) =
                DP (rrPath q (e 0) h (v q) (v (q + h • e 0)) t) := fun t ht => by
              rw [uIcc_of_le zero_le_one] at ht
              exact (fderivWithin_of_mem_nhds (mem_of_superset (hW₀.mem_nhds (hpath0 q hq t ht))
                (prod_mono hO₁K₁ ball_subset_closedBall))).symm
            have hB : rrPathB P q (e 0) h (v q) (v (q + h • e 0)) = aH h q := by
              unfold rrPathB
              exact intervalIntegral.integral_congr fun t ht => by
                simp only [Q]
                rw [← hfd t ht]
            have hF : rrPathF P q (e 0) h (v q) (v (q + h • e 0)) = fH h q := by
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
              (rrPathB P q (e 0) h (v q) (v (q + h • e 0))
                (chartDifferential (rrDiffQuot u (e 0) h) q) +
                rrPathF P q (e 0) h (v q) (v (q + h • e 0)))) :=
              integral_congr_ae (Eventually.of_forall hpt)
          _ = ∫ q in O₁, fderiv ℝ χ q (WithLp.toLp 2
              (rrPathB P q (e 0) h (v q) (v (q + h • e 0))
                (chartDifferential (rrDiffQuot u (e 0) h) q) +
                rrPathF P q (e 0) h (v q) (v (q + h • e 0)))) :=
              (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
                rw [← hpt]; exact hzero q fun h' => hq (hO₂O₁ (hχs h'))).symm
          _ = 0 := hdq.2)
    exact hout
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
  have hlimit := rgh_holder_limit (S := rrClosedPatch q₀ r₃) (O := rrPatch q₀ r₃)
    (rrPatch_subset_rrClosedPatch q₀ r₃) (rb_rrClosedPatch_subset_closure d.hq₀ hr₃)
    (w := fun q => v q 0) ((continuous_apply 0).comp_continuousOn (hvc.mono hS₃K))
    (wn := fun n => wH (hn n))
    (fun n => (hstep (hn n) (hnpos n) (hnle n)))
    (fun q hq => by
      have hq1 : q ∈ O₁ := hO₂O₁ (hO₃O₂ hq)
      have hl : HasDerivAt (fun t : ℝ => u (q + t • e 0)) (v q 0) 0 := by
        have hline : HasDerivAt (fun t : ℝ => q + t • e 0) (e 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).const_add q
        have h1 := (hdu₁ q hq1).1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
        rw [rb_fderiv_basis_eq (hdu₁ q hq1).2] at h1
        exact h1
      have := hl.tendsto_slope_zero.comp hntend
      refine this.congr fun n => ?_
      simp [wH, rrDiffQuot, smul_eq_mul])
  exact ⟨r₃, α, (C * M).toNNReal, hr₃, hr₃r, hα, hlimit⟩
/-- Hölder components give a Hölder covector field on a bounded set. -/
theorem rgh_holder_of_components {S : Set ChartPlane} {v : ChartPlane → Covector} {D : ℝ≥0}
    (hD : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) {K₀ K₁ γ₀ γ₁ : ℝ≥0}
    (h₀ : HolderOnWith K₀ γ₀ (fun q => v q 0) S) (h₁ : HolderOnWith K₁ γ₁ (fun q => v q 1) S) :
    HolderOnWith (max (K₀ * D ^ ((γ₀ : ℝ) - (min γ₀ γ₁ : ℝ≥0)))
      (K₁ * D ^ ((γ₁ : ℝ) - (min γ₀ γ₁ : ℝ≥0)))) (min γ₀ γ₁) v S := by
  set C₀ : ℝ≥0 := K₀ * D ^ ((γ₀ : ℝ) - (min γ₀ γ₁ : ℝ≥0))
  set C₁ : ℝ≥0 := K₁ * D ^ ((γ₁ : ℝ) - (min γ₀ γ₁ : ℝ≥0))
  have h₀' : HolderOnWith (max C₀ C₁) (min γ₀ γ₁) (fun q => v q 0) S :=
    (h₀.of_le hD (min_le_left γ₀ γ₁)).mono_const (le_max_left C₀ C₁)
  have h₁' : HolderOnWith (max C₀ C₁) (min γ₀ γ₁) (fun q => v q 1) S :=
    (h₁.of_le hD (min_le_right γ₀ γ₁)).mono_const (le_max_right C₀ C₁)
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  fin_cases i
  · exact h₀'.dist_le hx hy
  · exact h₁'.dist_le hx hy

/-- **Face normal Hölder step** (ours, application-specific; the only remaining nonlinear
input): `ReconstructionNormalHolderStep` at face centres `q₀ 0 = 0`. -/
def ReconstructionFaceNormalHolderStep : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) (γ Kt : ℝ≥0),
    RGHData P U u ψ v q₀ r → q₀ 0 = 0 → 0 < γ →
    HolderOnWith Kt γ (fun q => v q 1) (rrClosedPatch q₀ r) →
    ∃ r' : ℝ, ∃ β K : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < β ∧
      HolderOnWith K β v (rrClosedPatch q₀ r')

/-- The general normal step implies the face normal step. -/
theorem reconstructionFaceNormalHolderStep_of_normal (h : ReconstructionNormalHolderStep) :
    ReconstructionFaceNormalHolderStep :=
  fun P U u ψ v q₀ r γ Kt d _ hγ h₁ => h P U u ψ v q₀ r γ Kt d hγ h₁

/-- **The abstract gradient Hölder premise from the linear `C^α` premise and the face normal
step.** At a face centre: the tangential step and the face normal step. At an interior centre:
on a patch of radius at most `q₀ 0 / 2`, the tangential step and
`rgh_normalComponent_interior`, combined componentwise. -/
theorem reconstructionQuasilinearChartGradientHolderPremise_of_flatHolder_face
    (hLH : ReconstructionFlatDivergenceHolderPremise)
    (hface : ReconstructionFaceNormalHolderStep) :
    ReconstructionQuasilinearChartGradientHolderPremise := by
  intro P U u ψ v q₀ r hq₀ hr hU hP hPpos hu hdu hvc hvU hψ hfc hweak
  have d : RGHData P U u ψ v q₀ r :=
    ⟨hq₀, hr, hU, hP, hPpos, hu, hdu, hvc, hvU, hψ, hfc, hweak⟩
  have htan := reconstructionTangentialHolderStep_of_flatHolder hLH
  rcases hq₀.eq_or_lt with h0 | hpos
  · obtain ⟨r₁, γ, Kt, hr₁, hr₁r, hγ, h₁⟩ := htan P U u ψ v q₀ r d
    obtain ⟨r₂, β, K, hr₂, hr₂r, hβ, h₂⟩ :=
      hface P U u ψ v q₀ r₁ γ Kt (d.mono hr₁ hr₁r) h0.symm hγ h₁
    exact ⟨r₂, β, K, hr₂, hr₂r.trans hr₁r, hβ, h₂⟩
  · set r'' := min r (q₀ 0 / 2) with hr''
    have hr''pos : 0 < r'' := lt_min hr (by positivity)
    have hr''r : r'' ≤ r := min_le_left _ _
    have hr''int : r'' < q₀ 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have d'' := d.mono hr''pos hr''r
    obtain ⟨r₁, γ₁, K₁, hr₁, hr₁r, hγ₁, h₁⟩ := htan P U u ψ v q₀ r'' d''
    obtain ⟨r₀, γ₀, K₀, hr₀, hr₀r, hγ₀, h₀⟩ := rgh_normalComponent_interior hLH d'' hr''int
    set r' := min r₀ r₁
    have hr' : 0 < r' := lt_min hr₀ hr₁
    have hS₀ : rrClosedPatch q₀ r' ⊆ rrClosedPatch q₀ r₀ := rrClosedPatch_mono q₀ (min_le_left _ _)
    have hS₁ : rrClosedPatch q₀ r' ⊆ rrClosedPatch q₀ r₁ :=
      rrClosedPatch_mono q₀ (min_le_right _ _)
    have hD := rb_dist_le_rrClosedPatch (q₀ := q₀) hr'
    refine ⟨r', _, _, hr', (min_le_left _ _).trans (hr₀r.trans hr''r), lt_min hγ₀ hγ₁,
      rgh_holder_of_components (D := (2 * r').toNNReal) (fun x hx y hy => ?_)
        (h₀.mono hS₀) (h₁.mono hS₁)⟩
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hD x hx y hy)

/-- The planar `p`-specific premise from the linear `C^α` premise and the face normal step. -/
theorem reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_face {p : ℝ}
    (hLH : ReconstructionFlatDivergenceHolderPremise)
    (hface : ReconstructionFaceNormalHolderStep) :
    ReconstructionNoncriticalChartGradientHolderPremise p :=
  reconstructionNoncriticalChartGradientHolderPremise_of_quasilinear
    (reconstructionQuasilinearChartGradientHolderPremise_of_flatHolder_face hLH hface)

end PLaplaceGenus

#print axioms PLaplaceGenus.rgh_shift0_mem_closed
#print axioms PLaplaceGenus.rgh_shift0_mem_open
#print axioms PLaplaceGenus.rgh_diffQuot0_lipschitz
#print axioms PLaplaceGenus.rgh_diffQuot0_bound
#print axioms PLaplaceGenus.rgh_normalComponent_interior
#print axioms PLaplaceGenus.rgh_holder_of_components
#print axioms PLaplaceGenus.reconstructionFaceNormalHolderStep_of_normal
#print axioms PLaplaceGenus.reconstructionQuasilinearChartGradientHolderPremise_of_flatHolder_face
#print axioms PLaplaceGenus.reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_face
