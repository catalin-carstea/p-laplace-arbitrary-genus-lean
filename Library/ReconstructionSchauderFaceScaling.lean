import ReconstructionSchauderG1Assembly

/-!
# Reconstruction, G1 face premise: dilations

The data `RSZeroData` on the patch of radius `ρ ≤ 1` at `q` are transported by the dilation
`x ↦ ρ x` to data on the patch of radius `1` at `ρ⁻¹ q` (`rs_dilate`): the coefficients and the
gradient are composed with the dilation, and `w` becomes `x ↦ w (ρ x) / ρ`. Hölder constants do
not increase because `ρ ≤ 1`; the separate bounds `|w| ≤ Mw`, `‖f‖ ≤ Mf`, `[f]_β ≤ Hf` become
the single bound `M'` as soon as `Mw ≤ ρ M'`, `Mf ≤ M'` and `ρ^β Hf ≤ M'`.

A Hölder bound `H` of the dilated gradient on the patch of radius `s` at `ρ⁻¹ q` is the Hölder
bound `H ρ^{-β}` of `g` on the patch of radius `ρ s` at `q` (`rs_holder_undilate`).
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

theorem rs_smul_apply (ρ : ℝ) (x : ChartPlane) (i : Fin 2) : (ρ • x) i = ρ * x i := by
  simp

theorem rs_dist_smul {ρ : ℝ} (hρ : 0 < ρ) (x y : ChartPlane) :
    dist (ρ • x) (ρ • y) = ρ * dist x y := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hρ]

theorem rs_smul_mem_closedPatch {ρ : ℝ} (hρ : 0 < ρ) {q x : ChartPlane} {s : ℝ}
    (hx : x ∈ rrClosedPatch (ρ⁻¹ • q) s) : ρ • x ∈ rrClosedPatch q (ρ * s) := by
  refine ⟨?_, ?_⟩
  · have h1 : dist x (ρ⁻¹ • q) ≤ s := hx.1
    rw [mem_closedBall]
    have : q = ρ • (ρ⁻¹ • q) := by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [this, rs_dist_smul hρ]
    exact mul_le_mul_of_nonneg_left h1 hρ.le
  · show 0 ≤ (ρ • x) 0
    rw [rs_smul_apply]
    exact mul_nonneg hρ.le hx.2

theorem rs_smul_mem_patch {ρ : ℝ} (hρ : 0 < ρ) {q x : ChartPlane} {s : ℝ}
    (hx : x ∈ rrPatch (ρ⁻¹ • q) s) : ρ • x ∈ rrPatch q (ρ * s) := by
  refine ⟨?_, ?_⟩
  · have h1 : dist x (ρ⁻¹ • q) < s := hx.1
    rw [mem_ball]
    have : q = ρ • (ρ⁻¹ • q) := by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [this, rs_dist_smul hρ]
    exact mul_lt_mul_of_pos_left h1 hρ
  · show 0 < (ρ • x) 0
    rw [rs_smul_apply]
    exact mul_pos hρ hx.2

theorem rs_inv_smul_mem_closedPatch {ρ : ℝ} (hρ : 0 < ρ) {q y : ChartPlane} {s : ℝ}
    (hy : y ∈ rrClosedPatch q (ρ * s)) : ρ⁻¹ • y ∈ rrClosedPatch (ρ⁻¹ • q) s := by
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have h := rs_smul_mem_closedPatch (ρ := ρ⁻¹) hi (q := ρ⁻¹ • q) (s := ρ * s) (x := y)
    (by rwa [inv_inv, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul])
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h

theorem rs_inv_smul_mem_patch {ρ : ℝ} (hρ : 0 < ρ) {q y : ChartPlane} {s : ℝ}
    (hy : y ∈ rrPatch q (ρ * s)) : ρ⁻¹ • y ∈ rrPatch (ρ⁻¹ • q) s := by
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have h := rs_smul_mem_patch (ρ := ρ⁻¹) hi (q := ρ⁻¹ • q) (s := ρ * s) (x := y)
    (by rwa [inv_inv, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul])
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h

/-- Composition with a contraction keeps a Hölder constant. -/
theorem rs_holder_comp_smul {X : Type*} [PseudoMetricSpace X] {K β : ℝ≥0} {u : ChartPlane → X}
    {s t : Set ChartPlane} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hu : HolderOnWith K β u s)
    (hst : ∀ x ∈ t, ρ • x ∈ s) : HolderOnWith K β (fun x => u (ρ • x)) t :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    refine (hu.dist_le (hst x hx) (hst y hy)).trans ?_
    rw [rs_dist_smul hρ, Real.mul_rpow hρ.le dist_nonneg]
    have h1 : ρ ^ (β : ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρ1 β.coe_nonneg
    have h2 : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
    have h3 : 0 ≤ (K : ℝ) := K.coe_nonneg
    calc (K : ℝ) * (ρ ^ (β : ℝ) * dist x y ^ (β : ℝ))
        ≤ K * (1 * dist x y ^ (β : ℝ)) := by gcongr
      _ = K * dist x y ^ (β : ℝ) := by ring

/-- **Dilation of the data.** -/
theorem rs_dilate {β : ℝ≥0} {lam Lam ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {q : ChartPlane}
    {a : ChartPlane → Covector →L[ℝ] Covector} {f g : ChartPlane → Covector}
    {w : ChartPlane → ℝ} {M Kg : ℝ≥0} (d : RSZeroData β lam Lam ρ q a f g w M Kg)
    {Mw Mf Hf M' : ℝ≥0} (hw : ∀ x ∈ rrClosedPatch q ρ, |w x| ≤ Mw)
    (hfb : ∀ x ∈ rrClosedPatch q ρ, ‖f x‖ ≤ Mf) (hfh : HolderOnWith Hf β f (rrClosedPatch q ρ))
    (hMw : (Mw : ℝ) ≤ ρ * M') (hMf : Mf ≤ M') (hHf : ρ ^ (β : ℝ) * Hf ≤ M') :
    RSZeroData β lam Lam 1 (ρ⁻¹ • q) (fun x => a (ρ • x)) (fun x => f (ρ • x))
      (fun x => g (ρ • x)) (fun x => w (ρ • x) / ρ) M' Kg := by
  have hK : ∀ x ∈ rrClosedPatch (ρ⁻¹ • q) 1, ρ • x ∈ rrClosedPatch q ρ := fun x hx => by
    simpa using rs_smul_mem_closedPatch hρ hx
  have hO : ∀ x ∈ rrPatch (ρ⁻¹ • q) 1, ρ • x ∈ rrPatch q ρ := fun x hx => by
    simpa using rs_smul_mem_patch hρ hx
  have hsm : Continuous fun x : ChartPlane => ρ • x := continuous_const_smul ρ
  refine ⟨fun x hx => d.ell _ (hK x hx), fun x hx => d.abd _ (hK x hx),
    rs_holder_comp_smul hρ hρ1 d.ahol hK, fun x hx => (hfb _ (hK x hx)).trans (by exact_mod_cast hMf),
    ?_, ?_, fun x hx => ?_, fun x hx => ?_, rs_holder_comp_smul hρ hρ1 d.ghol hK,
    fun x hx h0 => ?_, fun χ hχ hχs => ?_⟩
  · -- Hölder bound of the dilated `f`.
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    refine (hfh.dist_le (hK x hx) (hK y hy)).trans ?_
    rw [rs_dist_smul hρ, Real.mul_rpow hρ.le dist_nonneg]
    have h2 : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc (Hf : ℝ) * (ρ ^ (β : ℝ) * dist x y ^ (β : ℝ))
        = (ρ ^ (β : ℝ) * Hf) * dist x y ^ (β : ℝ) := by ring
      _ ≤ M' * dist x y ^ (β : ℝ) := by gcongr
  · exact (d.wcont.comp hsm.continuousOn fun x hx => hK x hx).div_const ρ
  · rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ, mul_comm]
    exact (hw _ (hK x hx)).trans hMw
  · obtain ⟨hd, hdg⟩ := d.wdiff _ (hO x hx)
    have hsmd : HasFDerivAt (fun x : ChartPlane => ρ • x)
        (ρ • ContinuousLinearMap.id ℝ ChartPlane) x :=
      (hasFDerivAt_id x).const_smul ρ
    have hcomp : HasFDerivAt (fun x => w (ρ • x) / ρ)
        (ρ⁻¹ • ((fderiv ℝ w (ρ • x)).comp (ρ • ContinuousLinearMap.id ℝ ChartPlane))) x := by
      have := (hd.hasFDerivAt.comp x hsmd).const_smul ρ⁻¹
      convert this using 1
      funext y
      simp [div_eq_inv_mul]
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [← hdg]
    funext i
    simp only [chartDifferential]
    rw [hcomp.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp
  · simp only [div_eq_zero_iff]
    left
    refine d.face _ (hK x hx) ?_
    rw [rs_smul_apply, h0, mul_zero]
  · -- The weak equation, by the change of variables `y = ρ x`.
    set χ' : ChartPlane → ℝ := fun y => χ (ρ⁻¹ • y)
    have hχ'd : ContDiff ℝ ∞ χ' := hχ.comp (contDiff_const_smul ρ⁻¹)
    have hts : tsupport χ' ⊆ rrPatch q ρ := by
      have heq : χ' = χ ∘ (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne')) := rfl
      rw [heq, tsupport_comp_eq_preimage]
      intro y hy
      have h1 := hχs hy
      have h2 := hO _ h1
      simp only [Homeomorph.smulOfNeZero_apply, smul_smul, mul_inv_cancel₀ hρ.ne',
        one_smul] at h2
      exact h2
    have hW := d.weak χ' hχ'd hts
    set V : ChartPlane → ChartPlane := fun y => WithLp.toLp 2 (a y (g y) + f y)
    have hfd : ∀ y, fderiv ℝ χ' y = ρ⁻¹ • fderiv ℝ χ (ρ⁻¹ • y) := fun y => by
      have h1 : HasFDerivAt (fun y : ChartPlane => ρ⁻¹ • y)
          (ρ⁻¹ • ContinuousLinearMap.id ℝ ChartPlane) y := (hasFDerivAt_id y).const_smul ρ⁻¹
      have h2 := ((hχ.differentiable (by simp)) (ρ⁻¹ • y)).hasFDerivAt.comp y h1
      have he : χ' = χ ∘ HSMul.hSMul ρ⁻¹ := rfl
      rw [he, h2.fderiv]
      ext v
      simp
    -- Both integrals over the whole plane.
    have hz1 : ∀ y, y ∉ rrPatch q ρ → fderiv ℝ χ' y (V y) = 0 := fun y hy => by
      simp [fderiv_of_notMem_tsupport ℝ fun h' => hy (hts h')]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1] at hW
    have hz2 : ∀ x, x ∉ rrPatch (ρ⁻¹ • q) 1 →
        fderiv ℝ χ x (WithLp.toLp 2 (a (ρ • x) (g (ρ • x)) + f (ρ • x))) = 0 := fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ fun h' => hx (hχs h')]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
    set h : ChartPlane → ℝ := fun x => fderiv ℝ χ x (V (ρ • x))
    have hh : ∀ y, fderiv ℝ χ' y (V y) = ρ⁻¹ * h (ρ⁻¹ • y) := fun y => by
      rw [hfd]
      show ρ⁻¹ * fderiv ℝ χ (ρ⁻¹ • y) (V y) = ρ⁻¹ * fderiv ℝ χ (ρ⁻¹ • y) (V (ρ • ρ⁻¹ • y))
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    simp_rw [hh] at hW
    rw [integral_const_mul, Measure.integral_comp_smul] at hW
    have hc : ρ⁻¹ * |((ρ⁻¹) ^ Module.finrank ℝ ChartPlane)⁻¹| ≠ 0 := by positivity
    rw [smul_eq_mul, ← mul_assoc] at hW
    exact (mul_eq_zero.1 hW).resolve_left hc

/-- **Undoing the dilation** for a Hölder bound of the gradient. -/
theorem rs_holder_undilate {β : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ) {q : ChartPlane}
    {g : ChartPlane → Covector} {H s : ℝ}
    (h : HolderOnWith H.toNNReal β (fun x => g (ρ • x)) (rrClosedPatch (ρ⁻¹ • q) s)) :
    HolderOnWith (H * ρ ^ (-(β : ℝ))).toNNReal β g (rrClosedPatch q (ρ * s)) := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hm : ∀ z ∈ rrClosedPatch q (ρ * s), ρ⁻¹ • z ∈ rrClosedPatch (ρ⁻¹ • q) s :=
    fun z hz => rs_inv_smul_mem_closedPatch hρ hz
  have h1 := h.dist_le (hm x hx) (hm y hy)
  simp only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] at h1
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  rw [rs_dist_smul hi, Real.mul_rpow hi.le dist_nonneg, Real.inv_rpow hρ.le,
    ← Real.rpow_neg hρ.le] at h1
  refine h1.trans ?_
  have h2 : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
  have h3 : 0 ≤ ρ ^ (-(β : ℝ)) := Real.rpow_nonneg hρ.le _
  rcases le_or_gt 0 H with hH | hH
  · rw [Real.coe_toNNReal _ hH, Real.coe_toNNReal _ (mul_nonneg hH h3)]
    exact le_of_eq (by ring)
  · rw [Real.toNNReal_of_nonpos hH.le]
    simp only [NNReal.coe_zero, zero_mul]
    exact (Real.coe_toNNReal' _).symm ▸ by positivity

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_holder_comp_smul
#print axioms PLaplaceGenus.rs_dilate
#print axioms PLaplaceGenus.rs_holder_undilate
