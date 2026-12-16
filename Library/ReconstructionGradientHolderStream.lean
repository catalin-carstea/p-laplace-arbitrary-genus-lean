import ReconstructionGradientHolderFlux

/-!
# The face flux step from the stream-function `C^α` estimate

In two dimensions a divergence-free flux is a rotated gradient: `P(q, ∂u) = J ∇S` for a stream
function `S` (`ReconstructionStreamFunctionPremise`, elementary calculus), with
`rghRot ξ = (-ξ 1, ξ 0)` and `∂₁S = P(q, ∂u)₀`. The tangential difference quotients
`S_h = (S(q + h e₁) - S(q)) / h` are stream functions of the linear fluxes
`B_h ∇v_h + F_h` of the difference-quotient equation (`rr_flux_sub_eq_integral`), where `v_h`, the
tangential difference quotient of `u`, has the smooth Dirichlet data of `ψ`. The linear premise
`ReconstructionFlatStreamHolderPremise` (the `C^α` estimate for the stream function of a
divergence-form equation with Dirichlet data on a flat face; equivalently, De Giorgi for the
conjugate conormal problem) bounds `S_h` in `C^α` uniformly in `h`, and in the limit `h → 0` the
normal flux component `P(q, ∂u)₀ = ∂₁S` is `C^α` (`reconstructionFaceFluxHolderStep_of_stream`).
-/

noncomputable section

open Set Filter Metric MeasureTheory Matrix
open scoped NNReal ContDiff Topology Interval

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The rotation `ξ ↦ (-ξ 1, ξ 0)` of covectors: `∇S = rghRot H` makes `S` a stream function of
`H` (`∂₀H₀ + ∂₁H₁ = 0`). -/
def rghRot : Covector →L[ℝ] Covector :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin !![(0 : ℝ), -1; 1, 0])

theorem rghRot_apply_zero (X : Covector) : rghRot X 0 = -X 1 := by
  simp [rghRot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem rghRot_apply_one (X : Covector) : rghRot X 1 = X 0 := by
  simp [rghRot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Stream functions** (elementary calculus, two dimensions). A flux `H` continuous on the
closed patch and weakly divergence free on the open patch has a stream function: `S` continuous
on the closed patch, differentiable on the open patch with `∇S = rghRot H`. (On the convex open
patch, by the Poincaré lemma for the weakly closed continuous `1`-form `-H₁ dq₀ + H₀ dq₁`; `S` is
Lipschitz, hence extends continuously to the closed patch.) -/
def ReconstructionStreamFunctionPremise : Prop :=
  ∀ (H : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ), 0 ≤ q₀ 0 → 0 < r →
    ContinuousOn H (rrClosedPatch q₀ r) →
    (∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ φ q (WithLp.toLp 2 (H q))) = 0) →
    ∃ S : ChartPlane → ℝ, ContinuousOn S (rrClosedPatch q₀ r) ∧
      ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ S q ∧ chartDifferential S q = rghRot (H q)

/-- **`C^α` estimate for the stream function of a divergence-form equation with Dirichlet data
on a flat face** (general linear regularity). With the notation of
`ReconstructionFlatDivergenceHolderPremise`: if `w` (with data `φ` on the face) and `S` satisfy
`∇S = rghRot (a ∇w + f)` on the open patch, i.e. `S` is a stream function of the flux of
`∂ᵢ(aⁱʲ ∂ⱼ w + fⁱ) = 0`, and `|S| ≤ M`, then `S` is `α`-Hölder with constant `C M` on the
half-size patch. `S` solves the conjugate equation `∂ᵢ(ãⁱʲ ∂ⱼ S + f̃ⁱ) = 0`, `ã = Jᵀ a⁻¹ J`, with
the conormal condition given by the tangential derivative of `φ` on the face, so this is De
Giorgi–Nash for a conormal problem (Gilbarg–Trudinger 8.24 after even reflection; Lieberman,
*Oblique Derivative Problems for Elliptic Equations*, Ch. 4). The interior values of `w` enter
only through `S`. -/
def ReconstructionFlatStreamHolderPremise : Prop :=
  ∀ (lam Lam r : ℝ) (δ : ℝ → ℝ), 0 < lam → 0 < r → (∀ ε : ℝ, 0 < ε → 0 < δ ε) →
  ∃ α : ℝ≥0, 0 < α ∧ ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g φg : ChartPlane → Covector) (w φ S : ChartPlane → ℝ) (M : ℝ≥0),
    0 ≤ q₀ 0 →
    (∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ a q η ⬝ᵥ η) →
    (∀ q ∈ rrClosedPatch q₀ r, ‖a q‖ ≤ Lam) →
    (∀ ε : ℝ, 0 < ε → ∀ x ∈ rrClosedPatch q₀ r, ∀ y ∈ rrClosedPatch q₀ r,
      dist x y < δ ε → dist (a x) (a y) ≤ ε) →
    ContinuousOn f (rrClosedPatch q₀ r) → (∀ q ∈ rrClosedPatch q₀ r, ‖f q‖ ≤ M) →
    ContinuousOn φ (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ φ q ∧ chartDifferential φ q = φg q) →
    (∀ q ∈ rrClosedPatch q₀ r, |φ q| ≤ M ∧ ‖φg q‖ ≤ M) →
    LipschitzOnWith M φg (rrClosedPatch q₀ r) →
    ContinuousOn w (rrClosedPatch q₀ r) → (∀ q ∈ rrClosedPatch q₀ r, |w q| ≤ M) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q) →
    ContinuousOn g (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → w q = φ q) →
    ContinuousOn S (rrClosedPatch q₀ r) → (∀ q ∈ rrClosedPatch q₀ r, |S q| ≤ M) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ S q ∧
      chartDifferential S q = rghRot (a q (g q) + f q)) →
    HolderOnWith (C * M).toNNReal α S (rrClosedPatch q₀ (r / 2))

/-- A function continuous on the closed patch with derivative bounded by `L` on the open patch is
`L`-Lipschitz on the closed patch. -/
theorem rgh_lipschitz_closedPatch {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    {F : ChartPlane → ℝ} (hF : ContinuousOn F (rrClosedPatch q₀ r)) {L : ℝ}
    (hd : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ F q ∧ ‖fderiv ℝ F q‖ ≤ L) :
    ∀ x ∈ rrClosedPatch q₀ r, ∀ y ∈ rrClosedPatch q₀ r, dist (F x) (F y) ≤ L * dist x y := by
  have hO : ∀ x ∈ rrPatch q₀ r, ∀ y ∈ rrPatch q₀ r, dist (F x) (F y) ≤ L * dist x y := by
    intro x hx y hy
    have := (rb_convex_rrPatch q₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F) (f' := fun z => fderiv ℝ F z) (C := L)
      (fun z hz => (hd z hz).1.hasFDerivAt.hasFDerivWithinAt) (fun z hz => (hd z hz).2) hy hx
    rw [dist_eq_norm, dist_eq_norm]
    exact this
  intro x hx y hy
  have hSO := rb_rrClosedPatch_subset_closure hq₀ hr
  have hOS := rrPatch_subset_rrClosedPatch q₀ r
  have hmem : (x, y) ∈ closure (rrPatch q₀ r ×ˢ rrPatch q₀ r) := by
    rw [closure_prod_eq]
    exact ⟨hSO hx, hSO hy⟩
  have hf : ContinuousOn (fun z : ChartPlane × ChartPlane => dist (F z.1) (F z.2))
      (rrClosedPatch q₀ r ×ˢ rrClosedPatch q₀ r) :=
    continuous_dist.comp_continuousOn (ContinuousOn.prodMk
      (hF.comp continuousOn_fst fun z (hz : z ∈ rrClosedPatch q₀ r ×ˢ rrClosedPatch q₀ r) =>
        hz.1)
      (hF.comp continuousOn_snd fun z (hz : z ∈ rrClosedPatch q₀ r ×ˢ rrClosedPatch q₀ r) =>
        hz.2))
  have hg : Continuous (fun z : ChartPlane × ChartPlane => L * dist z.1 z.2) :=
    continuous_const.mul (continuous_fst.dist continuous_snd)
  have hle : ∀ z ∈ rrPatch q₀ r ×ˢ rrPatch q₀ r, dist (F z.1) (F z.2) ≤ L * dist z.1 z.2 :=
    fun z hz => hO z.1 hz.1 z.2 hz.2
  have hfc : ContinuousWithinAt (fun z : ChartPlane × ChartPlane => dist (F z.1) (F z.2))
      (rrPatch q₀ r ×ˢ rrPatch q₀ r) (x, y) :=
    (hf (x, y) (mk_mem_prod hx hy)).mono (prod_mono hOS hOS)
  have key := ContinuousWithinAt.closure_le hmem hfc hg.continuousWithinAt hle
  exact key

/-- **The face flux step** from the stream-function `C^α` premise and the stream-function
lemma. (The hypotheses `q₀ 0 = 0` and the Hölder bound on `∂₁u` are not needed.) -/
theorem reconstructionFaceFluxHolderStep_of_stream
    (hSP : ReconstructionFlatStreamHolderPremise) (hSF : ReconstructionStreamFunctionPremise) :
    ReconstructionFaceFluxHolderStep := by
  intro P U u ψ v q₀ r _ _ d _ _ _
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
  -- the stream function of the flux on `K₁`
  set H : ChartPlane → Covector := fun q => P q (v q) with hHdef
  have hHc : ContinuousOn H K₁ :=
    hPT.continuousOn.comp (continuousOn_id.prodMk (hvc.mono hK₁K))
      (fun q hq => ⟨hq, ball_subset_closedBall (hvball q hq)⟩)
  obtain ⟨Sf, hSfc, hSfd⟩ := hSF H q₀ r₁ d.hq₀ hr₁ hHc (d.mono hr₁ hr₁r).hweak
  obtain ⟨MH, hMH⟩ := hK₁k.exists_bound_of_continuousOn hHc
  set LS : ℝ := ‖rbLin‖ * (‖rghRot‖ * MH)
  have hSfL : ∀ x ∈ K₁, ∀ y ∈ K₁, dist (Sf x) (Sf y) ≤ LS * dist x y :=
    rgh_lipschitz_closedPatch d.hq₀ hr₁ hSfc fun q hq => by
      refine ⟨(hSfd q hq).1, ?_⟩
      rw [rb_fderiv_eq_rbLin, (hSfd q hq).2]
      refine (rbLin.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (rghRot.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (hMH q (rrPatch_subset_rrClosedPatch _ _ hq)) (norm_nonneg _))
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
  -- uniform continuity of `v` on `K₁`, and the modulus `δv`
  have huc := Metric.uniformContinuousOn_iff.1
    (hK₁k.uniformContinuousOn_of_continuous (d.hvc.mono hK₁K))
  set δv : ℝ → ℝ := fun ε => if hε : 0 < ε then Classical.choose (huc ε hε) else 1
    with hδvdef
  have hδv : ∀ ε : ℝ, 0 < ε → 0 < δv ε ∧
      ∀ x ∈ K₁, ∀ y ∈ K₁, dist x y < δv ε → dist (v x) (v y) < ε := by
    intro ε hε
    simp only [hδvdef, hε, ↓reduceDIte]
    exact Classical.choose_spec (huc ε hε)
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
  have hshiftS : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ z ∈ S₂, z + h • e 1 ∈ K₁ :=
    fun h hh hle z hz => hshift z hz h (habs h hh hle)
  -- the modulus of the path averages, uniform in `h`
  set δP : ℝ≥0 → ℝ → ℝ := fun L ε => min (δv (ε / (2 * (L + 1)))) (ε / (2 * (L + 1)))
  have hδPpos : ∀ L : ℝ≥0, ∀ ε : ℝ, 0 < ε → 0 < δP L ε := fun L ε hε =>
    lt_min (hδv _ (by positivity)).1 (by positivity)
  have hmod : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Ψ : ChartPlane × Covector → X) (L : ℝ≥0), LipschitzOnWith L Ψ T →
      ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ ε : ℝ, 0 < ε → ∀ x ∈ S₂, ∀ y ∈ S₂, dist x y < δP L ε →
      dist (∫ t in (0 : ℝ)..1, Ψ (rrPath x (e 1) h (v x) (v (x + h • e 1)) t))
        (∫ t in (0 : ℝ)..1, Ψ (rrPath y (e 1) h (v y) (v (y + h • e 1)) t)) ≤ ε := by
    intro X _ _ _ Ψ L hΨ h hh hle ε hε x hx y hy hxy
    set ε' := ε / (2 * (L + 1)) with hε'
    have hε'pos : 0 < ε' := by positivity
    have hxy1 : dist x y < δv ε' := lt_of_lt_of_le hxy (min_le_left _ _)
    have hxy2 : dist x y < ε' := lt_of_lt_of_le hxy (min_le_right _ _)
    have h0 : dist (v x) (v y) ≤ ε' := ((hδv ε' hε'pos).2 x (hS₂K₁ hx) y (hS₂K₁ hy) hxy1).le
    have h1 : dist (v (x + h • e 1)) (v (y + h • e 1)) ≤ ε' := by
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
      exact rb_diffQuot_lipschitz hS₂c hΓD hLDΓ hh hS₂K₁ (hshiftS h hh hle) hx hy
  set Lam : ℝ := MDP * ‖ιr‖
  set Mr : ℝ := max (MDP * ‖z₁‖) (max (max (Lψ : ℝ) LΓ) (max (LDΓ : ℝ)
    (max (Lψ : ℝ) (‖rbLin‖ * Mv))))
  set M : ℝ≥0 := (max Mr LS).toNNReal
  have hMr : Mr ≤ M := (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hLSM : LS ≤ M := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hLDΓM : LDΓ ≤ M := by
    rw [← NNReal.coe_le_coe]
    exact (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hMr
  obtain ⟨α, hα, C, hC⟩ := hSP lam Lam r₂ (δP (LDP * ‖ιr‖₊)) hlam hr₂
    (hδPpos (LDP * ‖ιr‖₊))
  set SH : ℝ → ChartPlane → ℝ := fun h => rrDiffQuot Sf (e 1) h
  have hW₀ : IsOpen (O₁ ×ˢ ball ξ₀ ρ) := hO₁.prod isOpen_ball
  have hW : IsOpen (O₁ ×ˢ ball ξ₀ ε) := hO₁.prod isOpen_ball
  have hPW : ContDiffOn ℝ 1 Pt (O₁ ×ˢ ball ξ₀ ε) :=
    (d.hP.mono (prod_mono (hO₁K₁.trans hK₁K) hεU)).of_le (by simp)
  have hstep : ∀ h : ℝ, 0 < h → h ≤ h₀ →
      HolderOnWith (C * M).toNNReal α (SH h) (rrClosedPatch q₀ (r₂ / 2)) := by
    intro h hh hle
    have hah := habs h hh hle
    have hpath0 : ∀ q ∈ O₂, ∀ t ∈ Icc (0 : ℝ) 1,
        rrPath q (e 1) h (v q) (v (q + h • e 1)) t ∈ O₁ ×ˢ ball ξ₀ ρ := by
      intro q hq t ht
      refine ⟨hshiftO q hq (t * h) (rb_abs_mul_le ht hh hle), ?_⟩
      exact (convex_ball ξ₀ ρ) (hvball q (hO₁K₁ (hO₂O₁ hq)))
        (hvball _ (hO₁K₁ (hshiftO q hq h hah))) (by linarith [ht.2]) ht.1 (by ring)
    have hSHd : ∀ q ∈ O₂, DifferentiableAt ℝ (SH h) q ∧
        chartDifferential (SH h) q = rghRot (aH h q (gH h q) + fH h q) := by
      intro q hq
      obtain ⟨hd, hg⟩ := rr_diffQuot_chartDifferential hSfd (e 1) h (hO₂O₁ hq)
        (hshiftO q hq h hah)
      refine ⟨hd, ?_⟩
      rw [hg]
      have hfd : ∀ t ∈ uIcc (0 : ℝ) 1,
          fderiv ℝ Pt (rrPath q (e 1) h (v q) (v (q + h • e 1)) t) =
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
      have hsub := rr_flux_sub_eq_integral hW hPW q (e 1) h (v q) (v (q + h • e 1))
        fun t ht => ⟨(hpath0 q hq t ht).1, ball_subset_ball hρε.le (hpath0 q hq t ht).2⟩
      rw [hB, hF] at hsub
      have hH : H (q + h • e 1) - H q = aH h q (v (q + h • e 1) - v q) + h • fH h q := hsub
      rw [← map_sub, ← map_smul, hH, smul_add, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
        ← map_smul]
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
    have hfHb : ∀ q ∈ S₂, ‖fH h q‖ ≤ MDP * ‖z₁‖ := fun q hq => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := MDP * ‖z₁‖) (f := fun t => Ψf (rrPath q (e 1) h (v q) (v (q + h • e 1)) t))
        fun t ht => hΨfM _ (hpathT h hh hle q hq t (by
          rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
      rw [sub_zero, abs_one, mul_one] at this
      exact this
    have haHb : ∀ q ∈ S₂, ‖aH h q‖ ≤ Lam := fun q hq => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := MDP * ‖ιr‖) (f := fun t => Q (rrPath q (e 1) h (v q) (v (q + h • e 1)) t))
        fun t ht => hQM _ (hpathT h hh hle q hq t (by
          rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
      rw [sub_zero, abs_one, mul_one] at this
      exact this
    have hgc : ContinuousOn (gH h) S₂ := by
      have hsh : ContinuousOn (fun q : ChartPlane => q + h • e 1) S₂ :=
        continuousOn_id.add continuousOn_const
      have h1 : ContinuousOn (fun q => v (q + h • e 1)) S₂ :=
        ContinuousOn.comp (g := v) (hvc.mono hK₁K) hsh (hshiftS h hh hle)
      have h2 : ContinuousOn (fun q => v (q + h • e 1) - v q) S₂ :=
        h1.sub ((hvc.mono hK₁K).mono hS₂K₁)
      exact h2.const_smul h⁻¹
    have hout := hC q₀ (aH h) (fH h) (gH h) (φgH h) (wH h) (φH h) (SH h) M d.hq₀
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
      (fun q hq => rr_diffQuot_chartDifferential hψdiff (e 1) h (hO₂O₁ hq) (hshiftO q hq h hah))
      (fun q hq => ⟨(hφb q hq).trans (hMle (le_max_of_le_right (le_max_of_le_left
          (le_max_left _ _)))),
        (rb_diffQuot_bound hLΓ hh (hS₂K₁ hq) (hshiftS h hh hle q hq)).trans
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
      hgc
      hface
      (by
        have hsh : ContinuousOn (fun q : ChartPlane => q + h • e 1) S₂ :=
          continuousOn_id.add continuousOn_const
        exact continuousOn_const.mul ((hSfc.comp hsh (hshiftS h hh hle)).sub
          (hSfc.mono hS₂K₁)))
      (fun q hq => by
        have := hSfL _ (hshiftS h hh hle q hq) q (hS₂K₁ hq)
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, rb_norm_basis, mul_one,
          Real.norm_of_nonneg hh.le] at this
        simp only [SH, rrDiffQuot]
        rw [abs_mul, abs_inv, abs_of_pos hh]
        refine le_trans ?_ hLSM
        calc h⁻¹ * |Sf (q + h • e 1) - Sf q| ≤ h⁻¹ * (LS * h) := by gcongr
          _ = LS := by field_simp)
      hSHd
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
  have hS₃K₁ : rrClosedPatch q₀ r₃ ⊆ K₁ := rrClosedPatch_mono q₀ (hr₃r₂.trans hr₂r₁)
  have hlimit := rgh_holder_limit (S := rrClosedPatch q₀ r₃) (O := rrPatch q₀ r₃)
    (rrPatch_subset_rrClosedPatch q₀ r₃) (rb_rrClosedPatch_subset_closure d.hq₀ hr₃)
    (w := fun q => P q (v q) 0) ((continuous_apply 0).comp_continuousOn (hHc.mono hS₃K₁))
    (wn := fun n => SH (hn n))
    (fun n => (hstep (hn n) (hnpos n) (hnle n)))
    (fun q hq => by
      have hq1 : q ∈ O₁ := hO₂O₁ (hO₃O₂ hq)
      have hl : HasDerivAt (fun t : ℝ => Sf (q + t • e 1)) (P q (v q) 0) 0 := by
        have hline : HasDerivAt (fun t : ℝ => q + t • e 1) (e 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add q
        have h1 := (hSfd q hq1).1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
        rw [rb_fderiv_basis_eq (v := fun x => rghRot (H x)) (hSfd q hq1).2, rghRot_apply_one] at h1
        exact h1
      have := hl.tendsto_slope_zero.comp hntend
      refine this.congr fun n => ?_
      simp [SH, rrDiffQuot, smul_eq_mul])
  exact ⟨r₃, α, (C * M).toNNReal, hr₃, hr₃r, hα, hlimit⟩
end PLaplaceGenus

#print axioms PLaplaceGenus.rghRot_apply_zero
#print axioms PLaplaceGenus.rghRot_apply_one
#print axioms PLaplaceGenus.rgh_lipschitz_closedPatch
#print axioms PLaplaceGenus.reconstructionFaceFluxHolderStep_of_stream
