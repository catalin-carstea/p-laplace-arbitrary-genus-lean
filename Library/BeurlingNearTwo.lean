module

public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

public section

open Set Function Filter MeasureTheory TauCeti
open scoped NNReal ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev Ltwo := Lp ℂ 2 (volume : Measure ℂ)

private theorem exists_simple_extension (T : Ltwo →L[ℂ] Ltwo) :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[(volume : Measure ℂ)] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume), U s = T (hs.toLp s) := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {s | MemLp s 2 volume}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs => hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (ℂ →ₘ[(volume : Measure ℂ)] ℂ) :=
    { toFun := fun s => (T (s.2.toLp s) : ℂ →ₘ[(volume : Measure ℂ)] ℂ)
      map_add' := fun a b => by
        have h : T ((a + b).2.toLp (↑(a + b) : SimpleFunc ℂ ℂ)) =
            T (a.2.toLp a) + T (b.2.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Ltwo => (u : ℂ →ₘ[(volume : Measure ℂ)] ℂ)) h
      map_smul' := fun c a => by
        have h : T ((c • a).2.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) = c • T (a.2.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Ltwo => (u : ℂ →ₘ[(volume : Measure ℂ)] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs => LinearMap.congr_fun hU ⟨s, hs⟩⟩

private theorem beurlingLp_interpolated_bound {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * 4⁻¹)
    {C : ℝ≥0} (hC : 0 < C)
    (hFour : ∀ f : Ltwo, eLpNorm (beurlingL2 ℂ f) 4 volume ≤ C * eLpNorm f 4 volume) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖beurlingLp (F := ℂ) p hp hpTop‖ ≤ (C ^ θ : ℝ≥0) := by
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  apply norm_beurlingLp_le hp hpTop
  intro f
  by_cases hf : MemLp f p volume
  · obtain ⟨U, hU⟩ := exists_simple_extension (beurlingL2 ℂ)
    have hAt2 (s : SimpleFunc ℂ ℂ) : eLpNorm (U s) 2 volume ≤ (1 : ℝ≥0) * eLpNorm s 2 volume := by
      by_cases hs : MemLp s 2 volume
      · rw [hU s hs]
        exact (ContinuousLinearMap.eLpNorm_apply_le_of_norm_le _ norm_beurlingL2_le _).trans_eq
          (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
      · simp only [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hs,
          ENNReal.coe_one, one_mul, le_top]
    have hAt4 (s : SimpleFunc ℂ ℂ) : eLpNorm (U s) 4 volume ≤ C * eLpNorm s 4 volume := by
      by_cases hs : MemLp s 2 volume
      · rw [hU s hs]
        exact (hFour (hs.toLp s)).trans_eq (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
      · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hs,
          ENNReal.mul_top (by exact_mod_cast hC.ne')]
        exact le_top
    have hS (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume) :
        eLpNorm (beurlingL2 ℂ (hs.toLp s)) p volume ≤ (↑(C ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm s p volume := by
      have h := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U)
        (μ := (volume : Measure ℂ)) one_le_two (by norm_num : (1 : ℝ≥0∞) ≤ 4)
        hθ hpθ hpθ hpTop hAt2 hAt4 s
      rw [hU s hs] at h
      simpa only [NNReal.one_rpow, one_mul] using h
    exact (beurlingL2 ℂ).continuous.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top hS f
  · have h : eLpNorm f p volume = ∞ := by
      by_contra hfinite
      exact hf (lt_top_iff_ne_top.2 hfinite)
    rw [h, ENNReal.mul_top (by exact_mod_cast (NNReal.rpow_pos (p := θ) hC).ne')]
    exact le_top

/-- For every prescribed strict ellipticity bound, an exponent above
two can be chosen so that the Beurling norm times that bound is
strictly below one. -/
theorem exists_beurlingLp_norm_lt_for_ellipticity (K : ℝ≥0) (hK : K < 1) :
    ∃ (p : ℝ≥0∞) (hp : 2 < p) (hpTop : p ≠ ∞),
      letI : Fact (1 ≤ p) := ⟨((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp).le⟩
      K * ‖beurlingLp (F := ℂ) p ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpTop‖ < 1 := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_beurlingL2_le (F := ℂ)
    (by norm_num : (1 : ℝ≥0∞) < 4) (by simp : (4 : ℝ≥0∞) ≠ ∞)
  let C := max C₀ 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hFour (f : Ltwo) : eLpNorm (beurlingL2 ℂ f) 4 volume ≤ C * eLpNorm f 4 volume :=
    (hC₀ f).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 (le_max_left _ _)) zero_le)
  have hc : ContinuousAt (fun t : ℝ => (K : ℝ) * (C : ℝ) ^ t) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow (by exact_mod_cast hC.ne'))
  have hlt : (K : ℝ) * (C : ℝ) ^ (0 : ℝ) < 1 := by
    simpa using (show (K : ℝ) < 1 by exact_mod_cast hK)
  have hSmall : {t : ℝ | (K : ℝ) * (C : ℝ) ^ t < 1} ∈ 𝓝 0 :=
    hc.eventually (Iio_mem_nhds hlt)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.1 hSmall
  let θ := min (ε / 2) (1 / 2)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hθε : θ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hCθ : (K : ℝ) * (C : ℝ) ^ θ < 1 :=
    hBall (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hθ.1] using hθε)
  let t := 1 / 2 - θ / 4
  have ht : 0 < t := by dsimp [t]; linarith [hθ.2]
  have ht2 : t < 1 / 2 := by dsimp [t]; linarith [hθ.1]
  let p := (ENNReal.ofReal t)⁻¹
  have hp : 2 < p := by
    rw [← ENNReal.inv_lt_inv, inv_inv]
    have h := ENNReal.ofReal_lt_ofReal_iff (p := t) (by norm_num : (0 : ℝ) < 1 / 2)
    simpa using h.2 ht2
  have hpTop : p ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne'
  have hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * 4⁻¹ := by
    change (ENNReal.ofReal t)⁻¹⁻¹ = _
    rw [inv_inv]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h2, h4, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le), ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2.le) (by norm_num))
        (mul_nonneg hθ.1.le (by norm_num))]
    congr 1
    dsimp only [t]
    ring
  refine ⟨p, hp, hpTop, ?_⟩
  have hb := beurlingLp_interpolated_bound ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpTop hθ hpθ hC hFour
  exact (mul_le_mul_of_nonneg_left hb K.coe_nonneg).trans_lt (by exact_mod_cast hCθ)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_beurlingLp_norm_lt_for_ellipticity
