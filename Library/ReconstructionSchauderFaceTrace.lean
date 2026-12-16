import ReconstructionSchauderFaceSymm

/-!
# Reconstruction, G1 face premise: reduction to symmetric coefficients with zero conormal trace

`reconstructionFlatDivergenceSchauderConstFacePremise_of_trace` reduces the constant-coefficient
face premise to `ReconstructionFlatDivergenceSchauderTraceFacePremise`, the case where the
constant matrix is symmetric and `A₀₀ f₁ = A₁₀ f₀` on the face. The proof symmetrizes `A`
(`rs_symmetrize`) and subtracts the weakly divergence-free d'Alembert field
`rsTraceField (rsTraceFun q₀ m f)`, `m = A₁₀ / A₀₀`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

open TauCeti

/-- **Constant symmetric coefficient, zero conormal trace of `f`.** -/
def ReconstructionFlatDivergenceSchauderTraceFacePremise : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (lam Lam : ℝ), 0 < lam → ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
  ∀ (q₀ : ChartPlane) (A : Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
    q₀ 0 = 0 → rsEnt A 0 1 = rsEnt A 1 0 →
    (∀ q ∈ rrClosedPatch q₀ 1, q 0 = 0 → rsEnt A 0 0 * f q 1 = rsEnt A 1 0 * f q 0) →
    RSZeroData β lam Lam 1 q₀ (fun _ => A) f g w M Kg →
    HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ θ)

theorem rs_center_mem {q₀ : ChartPlane} (hq₀ : q₀ 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    q₀ ∈ rrClosedPatch q₀ r :=
  ⟨mem_closedBall_self hr, hq₀.symm.le⟩

theorem rs_lam_le_ent {β : ℝ≥0} {lam Lam r : ℝ} {q₀ : ChartPlane} {A : Covector →L[ℝ] Covector}
    {f g : ChartPlane → Covector} {w : ChartPlane → ℝ} {M Kg : ℝ≥0} (hq₀ : q₀ 0 = 0) (hr : 0 ≤ r)
    (d : RSZeroData β lam Lam r q₀ (fun _ => A) f g w M Kg) : lam ≤ rsEnt A 0 0 := by
  have h := d.ell q₀ (rs_center_mem hq₀ hr) (Pi.single 0 1)
  have hn : ‖(Pi.single 0 1 : Covector)‖ = 1 := by rw [Pi.norm_single, norm_one]
  rw [hn, dotProduct_single] at h
  simpa using h

theorem rs_traceField_continuous {h : ℝ → ℝ} (hc : Continuous h) : Continuous (rsTraceField h) := by
  have hp : Continuous fun x : ChartPlane => h (x 1 + x 0) :=
    hc.comp ((PiLp.continuous_apply 2 _ 1).add (PiLp.continuous_apply 2 _ 0))
  have hm : Continuous fun x : ChartPlane => h (x 1 - x 0) :=
    hc.comp ((PiLp.continuous_apply 2 _ 1).sub (PiLp.continuous_apply 2 _ 0))
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((hp.sub hm).div_const 2).neg
  · exact (hp.add hm).div_const 2

theorem rs_norm_traceField_le {h : ℝ → ℝ} {B : ℝ} (hB : ∀ t, |h t| ≤ B) (x : ChartPlane) :
    ‖rsTraceField h x‖ ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine (pi_norm_le_iff_of_nonneg hB0).2 fun i => ?_
  have h1 := abs_le.1 (hB (x 1 + x 0))
  have h2 := abs_le.1 (hB (x 1 - x 0))
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · simp only [rsTraceField, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    constructor <;> linarith
  · simp only [rsTraceField, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    constructor <;> linarith

theorem rs_two_rpow_le {β : ℝ≥0} (hβ1 : β ≤ 1) (d : ℝ) (hd : 0 ≤ d) :
    (2 * d) ^ (β : ℝ) ≤ 2 * d ^ (β : ℝ) := by
  rw [Real.mul_rpow zero_le_two hd]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd _)
  calc (2 : ℝ) ^ (β : ℝ) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hβ1)
    _ = 2 := Real.rpow_one 2

theorem rs_traceField_holder {β : ℝ≥0} (hβ1 : β ≤ 1) {h : ℝ → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ t t', |h t - h t'| ≤ H * |t - t'| ^ (β : ℝ)) (x y : ChartPlane) :
    dist (rsTraceField h x) (rsTraceField h y) ≤ 2 * H * dist x y ^ (β : ℝ) := by
  set d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have c0 := rs_abs_coord_le_dist x y 0
  have c1 := rs_abs_coord_le_dist x y 1
  have hu : |(x 1 + x 0) - (y 1 + y 0)| ≤ 2 * d := by
    rw [abs_le] at c0 c1 ⊢; constructor <;> linarith
  have hs : |(x 1 - x 0) - (y 1 - y 0)| ≤ 2 * d := by
    rw [abs_le] at c0 c1 ⊢; constructor <;> linarith
  have key : ∀ a b : ℝ, |a - b| ≤ 2 * d → |h a - h b| ≤ 2 * H * d ^ (β : ℝ) := fun a b hab =>
    (hH a b).trans (by
      calc H * |a - b| ^ (β : ℝ) ≤ H * (2 * d) ^ (β : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hab β.coe_nonneg) hH0
        _ ≤ H * (2 * d ^ (β : ℝ)) := mul_le_mul_of_nonneg_left (rs_two_rpow_le hβ1 d hd) hH0
        _ = 2 * H * d ^ (β : ℝ) := by ring)
  have k1 := abs_le.1 (key _ _ hu)
  have k2 := abs_le.1 (key _ _ hs)
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq, abs_le]
  fin_cases i
  · simp only [rsTraceField, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    constructor <;> linarith
  · simp only [rsTraceField, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    constructor <;> linarith

/-- **Reduction to the symmetric, zero-trace case.** -/
theorem reconstructionFlatDivergenceSchauderConstFacePremise_of_trace
    (hT : ReconstructionFlatDivergenceSchauderTraceFacePremise) :
    ReconstructionFlatDivergenceSchauderConstFacePremise := by
  intro β hβ hβ1 lam Lam hlam
  obtain ⟨θ, C, hθ, hθ2, hC⟩ := hT β hβ hβ1 lam (2 * Lam.toNNReal) hlam
  set κ : ℝ := 3 + 4 * (|Lam| / lam) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨θ, C * κ, hθ, hθ2, fun q₀ A f g w M Kg hq₀ d => ?_⟩
  have ds := rs_symmetrize hβ d
  set B := rsSym A
  have hq₀m := rs_center_mem hq₀ zero_le_one
  have hB00 : lam ≤ rsEnt B 0 0 := rs_lam_le_ent hq₀ zero_le_one ds
  have hB00p : 0 < rsEnt B 0 0 := hlam.trans_le hB00
  have hBn : ‖B‖ ≤ 2 * |Lam| := (ds.abd q₀ hq₀m).trans (by
    have : (Lam.toNNReal : ℝ) ≤ |Lam| := by
      rw [Real.coe_toNNReal']; exact max_le (le_abs_self _) (abs_nonneg _)
    linarith)
  set m := rsEnt B 1 0 / rsEnt B 0 0 with hm
  have hm_le : |m| ≤ 2 * (|Lam| / lam) := by
    rw [hm, abs_div, abs_of_pos hB00p, div_le_iff₀ hB00p]
    have h1 := (rs_abs_ent_le B 1 0).trans hBn
    have h2 : 2 * (|Lam| / lam) * lam ≤ 2 * (|Lam| / lam) * rsEnt B 0 0 :=
      mul_le_mul_of_nonneg_left hB00 (by positivity)
    have h3 : 2 * (|Lam| / lam) * lam = 2 * |Lam| := by field_simp
    linarith
  set h := rsTraceFun q₀ m f
  set G := rsTraceField h
  set f' : ChartPlane → Covector := fun x => f x - G x
  set M' : ℝ≥0 := κ.toNNReal * M
  have hM' : (M' : ℝ) = κ * M := by
    simp [M', Real.coe_toNNReal _ hκ0.le]
  have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
  have hhc : Continuous h := rs_traceFun_continuous hβ hq₀ d.fhol
  have hGc : Continuous G := rs_traceField_continuous hhc
  have hhb : ∀ t, |h t| ≤ (1 + |m|) * M := rs_abs_traceFun_le hq₀ d.fbd
  have hGb : ∀ x, ‖G x‖ ≤ (1 + |m|) * M := rs_norm_traceField_le hhb
  have hGh : ∀ x y, dist (G x) (G y) ≤ 2 * ((1 + |m|) * M) * dist x y ^ (β : ℝ) :=
    rs_traceField_holder hβ1.le (by positivity) (fun t t' => by
      have := rs_traceFun_holder (m := m) hq₀ d.fhol t t'
      simpa [h] using this)
  have hMM' : (M : ℝ) ≤ M' := by
    rw [hM']; nlinarith [abs_nonneg Lam, div_nonneg (abs_nonneg Lam) hlam.le]
  have hfc : ContinuousOn f (rrPatch q₀ 1) :=
    (d.fhol.continuousOn hβ).mono (rrPatch_subset_rrClosedPatch q₀ 1)
  have hgc : ContinuousOn g (rrPatch q₀ 1) :=
    (d.ghol.continuousOn hβ).mono (rrPatch_subset_rrClosedPatch q₀ 1)
  have key : RSZeroData β lam (2 * Lam.toNNReal) 1 q₀ (fun _ => B) f' g w M' Kg := by
    refine ⟨ds.ell, ds.abd, ds.ahol, fun q hq => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_,
      d.wcont, fun q hq => (d.wbd q hq).trans hMM', d.wdiff, d.ghol, d.face,
      fun χ hχ hχs => ?_⟩
    · refine (norm_sub_le _ _).trans ?_
      rw [hM']
      have := d.fbd q hq
      have := hGb q
      nlinarith [abs_nonneg m]
    · refine (dist_sub_sub_le _ _ _ _).trans ?_
      have h1 := d.fhol.dist_le hx hy
      have h2 := hGh x y
      have hdβ : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
      rw [hM']
      have h3 : (M : ℝ) * dist x y ^ (β : ℝ) + 2 * ((1 + |m|) * M) * dist x y ^ (β : ℝ) ≤
          κ * M * dist x y ^ (β : ℝ) := by
        have : (M : ℝ) + 2 * ((1 + |m|) * M) ≤ κ * M := by
          rw [hκ]; nlinarith [abs_nonneg m]
        nlinarith
      linarith
    · have hw := ds.weak χ hχ hχs
      have hpt : ∀ x, fderiv ℝ χ x (WithLp.toLp 2 ((fun _ => B) x (g x) + f' x)) =
          fderiv ℝ χ x (WithLp.toLp 2 ((fun _ => B) x (g x) + f x)) -
            fderiv ℝ χ x (WithLp.toLp 2 (G x)) := fun x => by
        rw [← map_sub, ← WithLp.toLp_sub]
        congr 2
        simp only [f']
        abel
      rw [rs_patch_integral_eq hχs] at hw ⊢
      have hG := rs_traceField_weak (r := 1) (q₀ := q₀) hhc hχ hχs
      rw [rs_patch_integral_eq hχs] at hG
      simp_rw [hpt]
      have hV1 : ContinuousOn (fun x => WithLp.toLp 2 (B (g x) + f x) : ChartPlane → ChartPlane)
          (rrPatch q₀ 1) :=
        (PiLp.continuous_toLp 2 _).comp_continuousOn
          ((B.continuous.comp_continuousOn hgc).add hfc)
      have hV2 : ContinuousOn (fun x => WithLp.toLp 2 (G x) : ChartPlane → ChartPlane)
          (rrPatch q₀ 1) :=
        ((PiLp.continuous_toLp 2 _).comp hGc).continuousOn
      rw [integral_sub (rs_integrable_pair hχ hχs hV1) (rs_integrable_pair hχ hχs hV2), hw, hG,
        sub_zero]
  have htr : ∀ q ∈ rrClosedPatch q₀ 1, q 0 = 0 →
      rsEnt B 0 0 * f' q 1 = rsEnt B 1 0 * f' q 0 := fun q hq hq0 => by
    have hh : h (q 1) = f q 1 - m * f q 0 := by
      simp only [h, rsTraceFun, rsFacePt_eq hq hq0]
    have hG0 : G q 0 = 0 := by
      simp [G, rsTraceField, hq0]
    have hG1 : G q 1 = h (q 1) := by
      simp only [G, rsTraceField, hq0, add_zero, sub_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    simp only [f', Pi.sub_apply, hG0, hG1, hh, sub_zero, hm]
    field_simp
    ring
  have hfin := hC q₀ B f' g w M' Kg hq₀ (rsSym_symm A) htr key
  have he : C * (κ * M) = C * κ * M := by ring
  rw [hM', he] at hfin
  exact hfin

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderConstFacePremise_of_trace
