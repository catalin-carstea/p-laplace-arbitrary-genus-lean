import ReconstructionSchauderG1Coefficients

/-!
# Reconstruction, G1: the interior case

For a centre at distance more than `r` from the face the patch of radius `r` is the ball
`B(q₀, r)` and G1 is the interior Schauder estimate (Gilbarg–Trudinger, Theorem 8.32). We derive
it from Tau Ceti's interior estimate for `H¹` solutions
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`)
on `Ω₂ = B(q₀, 3r/4)` with `S = closedBall q₀ (r/2)` and `R = r/4`:

* `w` is read as `u₂ ∈ H¹(Ω₂)` (`rs_exists_w1p`) solving Tau Ceti's weak equation with
  `A = rsMat ∘ a` and `G = -rsVec ∘ f` (`rs_energyFormH1_eq`);
* `‖∇u₂‖_{L²(Ω₂)} ≤ D M` by Caccioppoli on `B(q₀, r)` (`rs_caccioppoli_ball`), using `|w| ≤ M` and
  `‖G‖ ≤ 2M`;
* the precise representative of `∇u₂` is `rsVec ∘ g` on `Ω₂`, since `g` is continuous.

The result is `rs_interior_seminorm`.
-/

noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace Matrix
open scoped NNReal ContDiff Topology InnerProductSpace

namespace PLaplaceGenus

open TauCeti TauCeti.PDE TauCeti.MeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rs_continuous_rsMat : Continuous rsMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [rsMat, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact (continuous_apply i).comp
    (ContinuousLinearMap.apply ℝ Covector (Pi.single j 1)).continuous

theorem rs_pos_of_mem_closedBall {c q : E} {s : ℝ} (hs : s < c 0) (hq : q ∈ closedBall c s) :
    0 < q 0 := by
  have h1 : |q 0 - c 0| ≤ dist q c := by
    have := PiLp.norm_apply_le (p := 2) (q - c) 0
    rw [dist_eq_norm]
    simpa using this
  have := (abs_le.1 (h1.trans hq)).1
  linarith

set_option maxHeartbeats 1000000 in
/-- **Interior case of G1** (seminorm form). -/
theorem rs_interior_seminorm (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1) (lam Lam r : ℝ)
    (hlam : 0 < lam) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
      (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
      r < q₀ 0 → RSZeroData β lam Lam r q₀ a f g w M Kg →
      HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ (r / 2)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, L = Lam.toNNReal := ⟨_, rfl⟩
  obtain ⟨Cs, hCs0, hS⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := 1) hβ hβ1 (lam := lam / 4) (Lam := 2 * L + lam)
      (M := ((2 * L : ℝ≥0) : ℝ) * (r / 4) ^ (β : ℝ))
  obtain ⟨Cc, hCc0, hcacc⟩ := rs_caccioppoli_ball
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 2 * ((2 * (2 * L + lam) / (lam / 4)) ^ 2 + 2 / (lam / 4)) :=
    ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 2 * (2 / (lam / 4) ^ 2 + 2 / (lam / 4)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = volume.real (ball (0 : E) r) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (A₁ * (Cc / (r - 3 * r / 4)) ^ 2 + c₁ * 4) * V := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (r / 4) ^ (-((((1 : ℕ) : ℝ) + 1) / 2 + (β : ℝ))) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨Cs * (2 + P * √X), ?_⟩
  intro q₀ a f g w M Kg hq d
  set K := rrClosedPatch q₀ r
  have hr4 : 0 < r / 4 := by positivity
  -- Geometry: the closed ball is in the open half plane.
  have hcb : closedBall q₀ r ⊆ K := fun q hq' =>
    ⟨hq', (rs_pos_of_mem_closedBall hq hq').le⟩
  have hball : ∀ s ≤ r, (ball q₀ s : Set E) ⊆ rrPatch q₀ r := fun s hs q hq' =>
    ⟨ball_subset_ball hs hq', rs_pos_of_mem_closedBall hq
      (ball_subset_closedBall (ball_subset_ball hs hq'))⟩
  have hballK : ∀ s ≤ r, (ball q₀ s : Set E) ⊆ K := fun s hs q hq' =>
    rrPatch_subset_rrClosedPatch q₀ r (hball s hs hq')
  let Ω₁ : Opens E := ⟨ball q₀ r, isOpen_ball⟩
  let Ω₂ : Opens E := ⟨ball q₀ (3 * r / 4), isOpen_ball⟩
  have hΩ₁ : (Ω₁ : Set E) ⊆ rrPatch q₀ r := hball r le_rfl
  have hΩ₂ : (Ω₂ : Set E) ⊆ rrPatch q₀ r := hball _ (by linarith)
  have hΩ₁K : (Ω₁ : Set E) ⊆ K := hballK r le_rfl
  have hΩ₂K : (Ω₂ : Set E) ⊆ K := hballK _ (by linarith)
  -- Continuity and bounds.
  have hgc : ContinuousOn g K := d.ghol.continuousOn hβ
  have hac : ContinuousOn a K := d.ahol.continuousOn hβ
  have hfc : ContinuousOn f K := d.fhol.continuousOn hβ
  obtain ⟨B, hB⟩ := (rb_isCompact_rrClosedPatch q₀ r).exists_bound_of_continuousOn hgc
  -- The `H¹` readings on `Ω₁` and `Ω₂`.
  obtain ⟨u₁, hu₁v, hu₁g⟩ := rs_exists_w1p (Ω := Ω₁) measure_ball_lt_top.ne
    (fun q hq' => d.wdiff q (hΩ₁ hq')) (hgc.mono hΩ₁K) (fun q hq' => d.wbd q (hΩ₁K hq'))
    (fun q hq' => hB q (hΩ₁K hq'))
  obtain ⟨u₂, -, hu₂g⟩ := rs_exists_w1p (Ω := Ω₂) measure_ball_lt_top.ne
    (fun q hq' => d.wdiff q (hΩ₂ hq')) (hgc.mono hΩ₂K) (fun q hq' => d.wbd q (hΩ₂K hq'))
    (fun q hq' => hB q (hΩ₂K hq'))
  have hweak₁ := fun φ => rs_energyFormH1_eq hΩ₁ (hac.mono hΩ₁K) (hfc.mono hΩ₁K)
    (hgc.mono hΩ₁K) u₁ hu₁g d.weak φ
  have hweak₂ := fun φ => rs_energyFormH1_eq hΩ₂ (hac.mono hΩ₂K) (hfc.mono hΩ₂K)
    (hgc.mono hΩ₂K) u₂ hu₂g d.weak φ
  -- Caccioppoli on `Ω₁`.
  have hell₁ := rs_uniformlyEllipticOn (S := (Ω₁ : Set E)) hlam
    (fun q hq' => d.ell q (hΩ₁K hq')) (fun q hq' => d.abd q (hΩ₁K hq'))
  rw [← hL] at hell₁
  have hm₁ := Ω₁.isOpen.measurableSet
  have hAm : AEStronglyMeasurable (fun q => rsMat (a q)) (volume.restrict (Ω₁ : Set E)) :=
    ContinuousOn.aestronglyMeasurable (β := Fin 2 → Fin 2 → ℝ)
      (rs_continuous_rsMat.comp_continuousOn (hac.mono hΩ₁K)) hm₁
  have hGm : AEStronglyMeasurable (fun q => -rsVec (f q)) (volume.restrict (Ω₁ : Set E)) :=
    ((rs_continuous_vec.comp_continuousOn (hfc.mono hΩ₁K)).neg).aestronglyMeasurable hm₁
  have hGb : ∀ q ∈ (Ω₁ : Set E), ‖-rsVec (f q)‖ ≤ 2 * M := fun q hq' => by
    rw [norm_neg]
    exact (rs_norm_vec_le _).trans (by linarith [d.fbd q (hΩ₁K hq')])
  have hfin₁ : IsFiniteMeasure (volume.restrict (Ω₁ : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hcac := hcacc hell₁ hAm hGm hGb hfin₁ hweak₁ q₀ (r := 3 * r / 4) (R := r) (by linarith)
    subset_rfl
  rw [← hA₁, ← hc₁] at hcac
  -- The two integrals on the right.
  have hvol : volume.real (ball q₀ r) = V := by
    rw [hV, measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  have hI1 : ∫ x in ball q₀ r, W1p.value u₁ x ^ 2 ≤ M ^ 2 * V := by
    rw [← hvol]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top ?_
    filter_upwards [hu₁v, ae_restrict_mem (measurableSet_ball : MeasurableSet (ball q₀ r))]
      with x hx hxb
    rw [hx, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (d.wbd x (hΩ₁K hxb)) 2
  have hI2 : ∫ x in ball q₀ r, c₁ * ‖-rsVec (f x)‖ ^ 2 ≤ c₁ * 4 * M ^ 2 * V := by
    rw [← hvol]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x hxb => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := hGb x hxb
    have h2 : ‖-rsVec (f x)‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  -- The `L²` norm of `∇u₂`.
  have hgrad₂ : ‖W1p.gradient u₂‖ ^ 2 ≤ X * M ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hsub : (Ω₂ : Set E) ⊆ Ω₁ := ball_subset_ball (by linarith)
    have heq : ∫ x in (Ω₂ : Set E), ‖W1p.gradient u₂ x‖ ^ 2 =
        ∫ x in ball q₀ (3 * r / 4), ‖W1p.gradient u₁ x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hu₂g, ae_restrict_of_ae_restrict_of_subset hsub hu₁g] with x h2 h1
      rw [h1, h2]
    rw [heq]
    refine hcac.trans ?_
    have hrr : r - 3 * r / 4 = r / 4 := by ring
    have hk : 0 ≤ A₁ * (Cc / (r - 3 * r / 4)) ^ 2 := by positivity
    calc A₁ * (Cc / (r - 3 * r / 4)) ^ 2 * (∫ x in ball q₀ r, W1p.value u₁ x ^ 2) +
          ∫ x in ball q₀ r, c₁ * ‖-rsVec (f x)‖ ^ 2
        ≤ A₁ * (Cc / (r - 3 * r / 4)) ^ 2 * (M ^ 2 * V) + c₁ * 4 * M ^ 2 * V :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 hk) hI2
      _ = X * M ^ 2 := by rw [hX]; ring
  have hgrad₂' : ‖W1p.gradient u₂‖ ≤ √X * M := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq M.coe_nonneg, ← Real.sqrt_mul hX0]
    exact Real.sqrt_le_sqrt hgrad₂
  -- Tau Ceti's interior estimate on `S = closedBall q₀ (r/2)` with `R = r/4`.
  have hth : thickening (r / 4) (closedBall q₀ (r / 2)) = ball q₀ (3 * r / 4) := by
    rw [thickening_closedBall hr4 (by positivity)]
    congr 1
    ring
  have hSK : closedBall q₀ (r / 2) ⊆ K := (closedBall_subset_closedBall (by linarith)).trans hcb
  have hthK : thickening (r / 4) (closedBall q₀ (r / 2)) ⊆ K := hth ▸ hΩ₂K
  have hellS := rs_uniformlyEllipticOn (S := closedBall q₀ (r / 2)) hlam
    (fun q hq' => d.ell q (hSK hq')) (fun q hq' => d.abd q (hSK hq'))
  rw [← hL] at hellS
  have hKa := rs_holder_matrixBilinearForm (d.ahol.mono hthK)
  rw [← hL] at hKa
  have hKG := rs_holder_neg_vec (d.fhol.mono hthK)
  have hH := hS hellS hKa hKG le_rfl hweak₂ hr4 (hth.trans_subset subset_rfl)
  rw [← hP] at hH
  have hpr : EqOn (preciseRepresentative volume (W1p.gradient u₂ : E → E))
      (fun q => rsVec (g q)) (Ω₂ : Set E) :=
    eqOn_preciseRepresentative_of_continuousOn Ω₂.isOpen (W1p.locallyIntegrableOn_gradient u₂)
      hu₂g (rs_continuous_vec.comp_continuousOn (hgc.mono hΩ₂K))
  have hSΩ₂ : closedBall q₀ (r / 2) ⊆ (Ω₂ : Set E) :=
    closedBall_subset_ball (by linarith)
  have hconst : Cs * (((2 * M : ℝ≥0) : ℝ) + P * ‖W1p.gradient u₂‖) ≤
      Cs * (2 + P * √X) * M := by
    have h1 : P * ‖W1p.gradient u₂‖ ≤ P * (√X * M) := mul_le_mul_of_nonneg_left hgrad₂' hP0
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 hCs0]
  have hCM : 0 ≤ Cs * (2 + P * √X) * M := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hxS : x ∈ closedBall q₀ (r / 2) := hx.1
  have hyS : y ∈ closedBall q₀ (r / 2) := hy.1
  have h := hH.dist_le hxS hyS
  rw [hpr (hSΩ₂ hxS), hpr (hSΩ₂ hyS)] at h
  rw [Real.coe_toNNReal _ hCM]
  have hd : dist (g x) (g y) ≤ dist (rsVec (g x)) (rsVec (g y)) := by
    rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub]
    exact rs_norm_le_norm_vec _
  refine hd.trans (h.trans ?_)
  have hdβ : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hdβ
  rw [Real.coe_toNNReal']
  exact max_le hconst hCM

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_interior_seminorm
