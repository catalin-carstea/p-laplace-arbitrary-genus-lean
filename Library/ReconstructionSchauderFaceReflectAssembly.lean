import ReconstructionSchauderFaceReflectWeak

/-!
# Reconstruction, G1 face premise: proof of the face premise

The reflected solution on the full ball `B(q₀, ρ)`, translated to the interior centre
`q₀ + 2ρ e₀`, satisfies `RSZeroData` there (`rs_reflected_data`); the interior estimate
`rs_local_interior` then bounds the Hölder seminorm of `g` on `K(q₀, ρ/2)`. This proves
`ReconstructionFlatDivergenceSchauderTraceFacePremise`, hence (by the reductions of
`ReconstructionSchauderFaceTrace` and `ReconstructionSchauderFaceAbsorb`) the face premise
`ReconstructionFlatDivergenceSchauderFacePremise` and the G1 premise
`ReconstructionFlatDivergenceSchauderPremise`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

open TauCeti

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {β : ℝ≥0} {lam Lam : ℝ} {q₀ : ChartPlane} {A : Covector →L[ℝ] Covector}
  {f g : ChartPlane → Covector} {w : ChartPlane → ℝ} {M Kg : ℝ≥0} {m ρ : ℝ}

theorem rs_shift_apply_zero (ρ : ℝ) (x : ChartPlane) : (x + (2 * ρ) • e 0) 0 = x 0 + 2 * ρ := by
  simp

theorem rs_dist_shift (ρ : ℝ) (x y : ChartPlane) :
    dist (x - (2 * ρ) • e 0) y = dist x (y + (2 * ρ) • e 0) := by
  rw [dist_eq_norm, dist_eq_norm]; congr 1; abel

/-- **The translated reflected data.** -/
theorem rs_reflected_data (hβ : 0 < β) (hβ1 : β < 1) (hq₀ : q₀ 0 = 0)
    (hs : rsEnt A 0 1 = rsEnt A 1 0) (hm : m * rsEnt A 0 0 = rsEnt A 1 0)
    (htr : ∀ q ∈ rrClosedPatch q₀ 1, q 0 = 0 → f q 1 = m * f q 0)
    (d : RSZeroData β lam Lam 1 q₀ (fun _ => A) f g w M Kg) (hρ : 0 < ρ)
    (hμ : (2 + 4 * |m|) * ρ ≤ 1) {M' Kg' : ℝ≥0} (hM1 : (1 + 2 * |m|) * M ≤ M')
    (hM2 : M + (1 + 2 * |m|) * M * (2 + 4 * |m|) ≤ M')
    (hK : Kg + (1 + 2 * |m|) * Kg * (2 + 4 * |m|) ≤ Kg') :
    RSZeroData β lam Lam ρ (q₀ + (2 * ρ) • e 0) (fun _ => A)
      (fun x => rsExtF m f (x - (2 * ρ) • e 0)) (fun x => rsExtG m g (x - (2 * ρ) • e 0))
      (fun x => rsExtW m w (x - (2 * ρ) • e 0)) M' Kg' := by
  set v : ChartPlane := (2 * ρ) • e 0
  set c : ChartPlane := q₀ + v
  have hm0 := abs_nonneg m
  have hMM : (M : ℝ) ≤ M' := le_trans (by nlinarith [M.coe_nonneg]) hM1
  have hq₀m := rs_center_mem hq₀ zero_le_one
  have hTc : ∀ x ∈ closedBall c ρ, x - v ∈ closedBall q₀ ρ := fun x hx => by
    rw [mem_closedBall, rs_dist_shift]; exact hx
  have hTb : ∀ x ∈ ball c ρ, x - v ∈ ball q₀ ρ := fun x hx => by
    rw [mem_ball, rs_dist_shift]; exact hx
  have hdT : ∀ x y : ChartPlane, dist (x - v) (y - v) = dist x y := fun x y => dist_sub_right _ _ _
  refine ⟨fun q _ η => d.ell q₀ hq₀m η, fun q _ => d.abd q₀ hq₀m,
    HolderOnWith.of_dist_le fun x _ y _ => by simp only [dist_self]; positivity,
    fun q hq => (rsExtF_norm_le hq₀ d hρ hμ (hTc q hq.1)).trans hM1,
    HolderOnWith.of_dist_le fun x hx y hy => ?_, ?_, fun q hq =>
      (rsExtW_abs_le hq₀ d hρ hμ (hTc q hq.1)).trans hMM, fun q hq => ?_,
    HolderOnWith.of_dist_le fun x hx y hy => ?_, fun q hq hq0 => ?_, fun χ hχ hχs => ?_⟩
  · have := rsExtF_holder hβ1 hq₀ d hρ hμ htr _ (hTc x hx.1) _ (hTc y hy.1)
    rw [hdT] at this
    exact this.trans (mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg dist_nonneg _))
  · exact (rsExtW_continuousOn hq₀ d hρ hμ).comp (continuous_id.sub continuous_const).continuousOn
      fun x hx => hTc x hx.1
  · have hd := (rsExtW_hasFDerivAt hβ hβ1 hq₀ d hρ hμ (hTb q hq.1)).comp q
      ((hasFDerivAt_id q).sub_const v)
    rw [ContinuousLinearMap.comp_id] at hd
    have hd' : HasFDerivAt (fun x => rsExtW m w (x - v)) (rbLin (rsExtG m g (q - v))) q := hd
    refine ⟨hd'.differentiableAt, funext fun i => ?_⟩
    simp only [chartDifferential]
    rw [hd'.fderiv, rbLin_apply_basis]
  · have := rsExtG_holder hβ hβ1 hq₀ d hρ hμ _ (hTc x hx.1) _ (hTc y hy.1)
    rw [hdT] at this
    exact this.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg dist_nonneg _))
  · exfalso
    have h1 := rs_abs_coord_le_dist q c 0
    have h2 : c 0 = 2 * ρ := by simp [c, v, hq₀]
    rw [hq0, h2, abs_le] at h1
    have := mem_closedBall.1 hq.1
    linarith [h1.1]
  · -- the weak equation, by translation
    have hχc : HasCompactSupport χ := rs_hasCompactSupport hχs
    rw [rs_patch_integral_eq hχs]
    set χ' : ChartPlane → ℝ := fun y => χ (y + v)
    have hχ' : ContDiff ℝ ∞ χ' := hχ.comp (contDiff_id.add contDiff_const)
    have hχ's : tsupport χ' ⊆ ball q₀ ρ := by
      have : tsupport χ' = (Homeomorph.addRight v) ⁻¹' tsupport χ :=
        tsupport_comp_eq_preimage χ (Homeomorph.addRight v)
      rw [this]
      intro y hy
      have h1 := (hχs hy).1
      rw [mem_ball] at h1 ⊢
      have : dist (y + v - v) q₀ = dist (y + v) c := rs_dist_shift ρ (y + v) q₀
      rw [add_sub_cancel_right] at this
      simp only [Homeomorph.coe_addRight] at h1
      linarith
    have hw := rsExt_weak hβ hβ1 hq₀ hs hm htr d hρ hμ hχ' hχ's
    have hfd : ∀ y, fderiv ℝ χ' y = fderiv ℝ χ (y + v) := fun _ =>
      fderiv_comp_add_right v
    simp only [hfd] at hw
    rw [← hw, ← integral_add_right_eq_self (μ := volume) _ v]
    simp only [add_sub_cancel_right]

/-- **The symmetric zero-trace face premise holds.** -/
theorem reconstructionFlatDivergenceSchauderTraceFacePremise :
    ReconstructionFlatDivergenceSchauderTraceFacePremise := by
  intro β hβ hβ1 lam Lam hlam
  obtain ⟨CI, hCI0, hI⟩ := rs_local_interior β hβ hβ1 lam Lam hlam
  set ℓ : ℝ := |Lam| / lam
  have hℓ : 0 ≤ ℓ := by positivity
  set ρ : ℝ := (2 + 4 * ℓ)⁻¹
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  set κ : ℝ := 1 + (1 + 2 * ℓ) * (2 + 4 * ℓ)
  refine ⟨ρ / 2, CI * κ * ρ⁻¹ * ρ ^ (-(β : ℝ)), by positivity, by linarith,
    fun q₀ A f g w M Kg hq₀ hs htr d => ?_⟩
  have hA00 : lam ≤ rsEnt A 0 0 := rs_lam_le_ent hq₀ zero_le_one d
  have hA00p : 0 < rsEnt A 0 0 := hlam.trans_le hA00
  set m : ℝ := rsEnt A 1 0 / rsEnt A 0 0
  have hmA : m * rsEnt A 0 0 = rsEnt A 1 0 := div_mul_cancel₀ _ hA00p.ne'
  have hmℓ : |m| ≤ ℓ := by
    have h1 : |rsEnt A 1 0| ≤ |Lam| :=
      ((rs_abs_ent_le A 1 0).trans (d.abd q₀ (rs_center_mem hq₀ zero_le_one))).trans
        (le_abs_self _)
    simp only [m, ℓ, abs_div, abs_of_pos hA00p]
    exact div_le_div₀ (abs_nonneg _) h1 hlam hA00
  have hm0 := abs_nonneg m
  have hμ : (2 + 4 * |m|) * ρ ≤ 1 := by
    have : (2 + 4 * |m|) * ρ ≤ (2 + 4 * ℓ) * ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hρ.le
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have htr' : ∀ q ∈ rrClosedPatch q₀ 1, q 0 = 0 → f q 1 = m * f q 0 := fun q hq hq0 => by
    have := htr q hq hq0
    simp only [m]
    rw [div_mul_eq_mul_div, eq_div_iff hA00p.ne']
    linear_combination this
  set M' : ℝ≥0 := κ.toNNReal * M
  have hκ : 0 ≤ κ := by positivity
  have hM' : (M' : ℝ) = κ * M := by simp [M', Real.coe_toNNReal _ hκ]
  have hM0 := M.coe_nonneg
  have hb1 : 1 + 2 * |m| ≤ 1 + 2 * ℓ := by linarith
  have hb2 : 2 + 4 * |m| ≤ 2 + 4 * ℓ := by linarith
  have hprod : (1 + 2 * |m|) * (2 + 4 * |m|) ≤ (1 + 2 * ℓ) * (2 + 4 * ℓ) :=
    mul_le_mul hb1 hb2 (by positivity) (by positivity)
  have hM2 : M + (1 + 2 * |m|) * M * (2 + 4 * |m|) ≤ M' := by
    rw [hM']
    have : (1 + 2 * |m|) * M * (2 + 4 * |m|) = (1 + 2 * |m|) * (2 + 4 * |m|) * M := by ring
    rw [this]
    nlinarith
  have hM1 : (1 + 2 * |m|) * M ≤ M' := by
    refine le_trans ?_ hM2
    have hp : 0 ≤ (1 + 2 * |m|) * (M : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 + 4 * |m| by linarith) hp
    linarith
  set Kg' : ℝ≥0 := (Kg + (1 + 2 * |m|) * Kg * (2 + 4 * |m|)).toNNReal
  have hK : Kg + (1 + 2 * |m|) * Kg * (2 + 4 * |m|) ≤ Kg' := Real.le_coe_toNNReal _
  have dR := rs_reflected_data hβ hβ1 hq₀ hs hmA htr' d hρ hμ hM1 hM2 hK
  have hc : ρ < (q₀ + (2 * ρ) • e 0) 0 := by rw [rs_shift_apply_zero, hq₀]; linarith
  have hloc := hI _ ρ _ _ _ _ M' Kg' hρ (by linarith) hc dR
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hxs : x + (2 * ρ) • e 0 ∈ rrClosedPatch (q₀ + (2 * ρ) • e 0) (ρ / 2) := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_add_right]; exact hx.1
    · rw [mem_ofPred_eq, rs_shift_apply_zero]; linarith [hx.2.out]
  have hys : y + (2 * ρ) • e 0 ∈ rrClosedPatch (q₀ + (2 * ρ) • e 0) (ρ / 2) := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_add_right]; exact hy.1
    · rw [mem_ofPred_eq, rs_shift_apply_zero]; linarith [hy.2.out]
  have h := hloc _ hxs _ hys
  simp only [add_sub_cancel_right, dist_add_right] at h
  have hgx : rsExtG m g x = g x := by simp [rsExtG, hx.2.out]
  have hgy : rsExtG m g y = g y := by simp [rsExtG, hy.2.out]
  rw [hgx, hgy] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  refine le_trans (le_of_eq ?_) (Real.le_coe_toNNReal _)
  rw [hM']
  ring

/-- **The constant-coefficient face premise.** -/
theorem reconstructionFlatDivergenceSchauderConstFacePremise :
    ReconstructionFlatDivergenceSchauderConstFacePremise :=
  reconstructionFlatDivergenceSchauderConstFacePremise_of_trace
    reconstructionFlatDivergenceSchauderTraceFacePremise

/-- **The face premise.** -/
theorem reconstructionFlatDivergenceSchauderFacePremise :
    ReconstructionFlatDivergenceSchauderFacePremise :=
  reconstructionFlatDivergenceSchauderFacePremise_of_const
    reconstructionFlatDivergenceSchauderConstFacePremise

/-- **The flat divergence-form Schauder premise (G1).** -/
theorem reconstructionFlatDivergenceSchauderPremise :
    ReconstructionFlatDivergenceSchauderPremise :=
  reconstructionFlatDivergenceSchauderPremise_of_face
    reconstructionFlatDivergenceSchauderFacePremise

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderTraceFacePremise
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderConstFacePremise
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderFacePremise
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderPremise
