import FieldMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PLaplaceGenus

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

variable {p : ℝ≥0∞}

/-- Restrict an Lp field to a measurable mask, extending by zero. -/
noncomputable def lpMask (f : Lp E p μ) {s : Set X} (hs : MeasurableSet s) : Lp E p μ :=
  (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)).toLp (s.indicator f)

theorem lpMask_ae (f : Lp E p μ) {s : Set X} (hs : MeasurableSet s) :
    (lpMask f hs : X → E) =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp _

/-- Restriction with zero extension is a contraction on the ambient
normed space, so vanishing on a measurable set is a closed constraint. -/
noncomputable def lpMaskL [Fact (1 ≤ p)] [NormedSpace ℝ E] {s : Set X} (hs : MeasurableSet s) :
    Lp E p μ →L[ℝ] Lp E p μ := by
  classical
  let L : Lp E p μ →ₗ[ℝ] Lp E p μ :=
    { toFun := fun f => lpMask f hs
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [lpMask_ae (f + g) hs, lpMask_ae f hs, lpMask_ae g hs,
          Lp.coeFn_add f g, Lp.coeFn_add (lpMask f hs) (lpMask g hs)] with x hfg hf hg hsum hsum'
        rw [hfg, hsum', Pi.add_apply, hf, hg]
        by_cases hx : x ∈ s
        · simpa only [Set.indicator_of_mem hx, Pi.add_apply] using hsum
        · simp [hx]
      map_smul' := by
        intro t f
        apply Lp.ext
        filter_upwards [lpMask_ae (t • f) hs, lpMask_ae f hs,
          Lp.coeFn_smul t f, Lp.coeFn_smul t (lpMask f hs)] with x htf hf hsmul hsmul'
        change lpMask (t • f) hs x = (t • lpMask f hs) x
        rw [htf, hsmul', Pi.smul_apply, hf]
        by_cases hx : x ∈ s
        · simpa only [Set.indicator_of_mem hx, Pi.smul_apply] using hsmul
        · simp [hx] }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lpMask_ae f hs] with x hx
  change ‖lpMask f hs x‖ ≤ ‖f x‖
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

theorem lpMaskL_eq_zero_iff [Fact (1 ≤ p)] [NormedSpace ℝ E] {s : Set X} (hs : MeasurableSet s)
    (f : Lp E p μ) : lpMaskL hs f = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → f x = 0 := by
  classical
  constructor
  · intro h
    change lpMask f hs = 0 at h
    have hzero := lpMask_ae f hs
    rw [h] at hzero
    filter_upwards [hzero, Lp.coeFn_zero E p μ] with x hx hx₀ hxs
    simpa only [Set.indicator_of_mem hxs, Pi.zero_apply] using hx.symm.trans hx₀
  · intro h
    apply Lp.ext
    filter_upwards [h, lpMask_ae f hs, Lp.coeFn_zero E p μ] with x hx hx' hx₀
    change lpMask f hs x = _
    rw [hx', hx₀]
    by_cases hxs : x ∈ s <;> simp [hxs, hx]

/-- The powered norm of the restricted field is the integral of its
powered pointwise norm over the masking set. -/
theorem norm_lpMaskL_rpow [Fact (1 ≤ p)] [NormedSpace ℝ E] {s : Set X} (hs : MeasurableSet s)
    (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤) (f : Lp E p μ) :
    ‖lpMaskL hs f‖ ^ p.toReal = ∫ x in s, ‖f x‖ ^ p.toReal ∂μ := by
  have hpos := ENNReal.toReal_pos hp₀ hpTop
  change ‖lpMask f hs‖ ^ p.toReal = _
  rw [norm_Lp_rpow_eq_integral _ hp₀ hpTop, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [lpMask_ae f hs] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h, Real.zero_rpow hpos.ne']

noncomputable abbrev l2Mask (f : Lp E 2 μ) {s : Set X} (hs : MeasurableSet s) : Lp E 2 μ :=
  lpMask f hs

theorem l2Mask_ae (f : Lp E 2 μ) {s : Set X} (hs : MeasurableSet s) :
    (l2Mask f hs : X → E) =ᵐ[μ] s.indicator f :=
  lpMask_ae f hs

noncomputable abbrev l2MaskL [NormedSpace ℝ E] {s : Set X} (hs : MeasurableSet s) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ := lpMaskL hs

theorem l2MaskL_eq_zero_iff [NormedSpace ℝ E] {s : Set X} (hs : MeasurableSet s)
    (f : Lp E 2 μ) : l2MaskL hs f = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → f x = 0 :=
  lpMaskL_eq_zero_iff hs f

/-- The masks converge in L² if almost every nonzero point is eventually retained. -/
theorem tendsto_l2Mask (f : Lp E 2 μ) {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n))
    (h : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ n in atTop, x ∈ s n) :
    Tendsto (fun n => l2Mask f (hs n)) atTop (𝓝 f) := by
  let F (n : ℕ) (x : X) := ‖(s n).indicator f x - f x‖ ^ (2 : ℕ)
  have hdom : Integrable (fun x => ‖f x‖ ^ (2 : ℕ)) μ :=
    (Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    have hi := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
      (f := fun _ => (0 : ℝ)) (fun x => ‖f x‖ ^ (2 : ℕ))
    suffices hh : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) by
      simpa using hh
    apply hi
    · intro n
      exact (((Lp.aestronglyMeasurable f).indicator (hs n)).sub (Lp.aestronglyMeasurable f)).norm.pow 2
    · exact hdom
    · intro n
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ s n
        · simp [F, hx]
        · simp [F, hx]
    · filter_upwards [h] with x hx
      apply tendsto_const_nhds.congr'
      by_cases hf : f x = 0
      · exact Eventually.of_forall fun n => by by_cases hn : x ∈ s n <;> simp [F, hf, hn]
      · filter_upwards [hx hf] with n hn
        simp [F, hn]
  have hid (n : ℕ) : ‖l2Mask f (hs n) - f‖ ^ (2 : ℕ) = ∫ x, F n x ∂μ := by
    have hnorm := norm_Lp_rpow_eq_integral (l2Mask f (hs n) - f)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    refine hnorm.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (l2Mask f (hs n)) f, l2Mask_ae f (hs n)] with x hsub hx
    change (l2Mask f (hs n) - f) x = l2Mask f (hs n) x - f x at hsub
    rw [hsub, hx]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hnorm : Tendsto (fun n => ‖l2Mask f (hs n) - f‖ ^ (2 : ℕ)) atTop (𝓝 (0 : ℝ)) :=
    hlim.congr (fun n => (hid n).symm)
  have hsq : Tendsto (fun n => Real.sqrt (‖l2Mask f (hs n) - f‖ ^ (2 : ℕ))) atTop
      (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  rw [Real.sqrt_zero] at hsq
  exact hsq.congr (fun n => Real.sqrt_sq (norm_nonneg _))

/-- A field supported on positive background sizes can be approximated by
bounded fields whose nonzero values occur at bounded and uniformly positive
background sizes. -/
theorem exists_l2_approx_separated_background (f : Lp E 2 μ) {a : X → ℝ}
    (ha : Measurable a) (hsupp : ∀ᵐ x ∂μ, f x ≠ 0 → 0 < a x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Lp E 2 μ) (δ C : ℝ), 0 < δ ∧ ‖g - f‖ < ε ∧
      ∀ᵐ x ∂μ, ‖g x‖ ≤ C ∧ (g x ≠ 0 → δ ≤ a x ∧ a x ≤ C) := by
  let s (n : ℕ) : Set X := {x | (n : ℝ)⁻¹ ≤ a x ∧ a x ≤ n ∧ ‖f x‖ ≤ n}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_le measurable_const ha).inter
      ((measurableSet_le ha measurable_const).inter
        (measurableSet_le (Lp.stronglyMeasurable f).norm.measurable measurable_const))
  have hstay : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ n in atTop, x ∈ s n := by
    filter_upwards [hsupp] with x hx
    intro hfx
    have hax := hx hfx
    obtain ⟨N, hN⟩ := exists_nat_ge (max (a x) (max ‖f x‖ (a x)⁻¹))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hmax : max (a x) (max ‖f x‖ (a x)⁻¹) ≤ n := hN.trans hNn
    simp only [max_le_iff] at hmax
    change (n : ℝ)⁻¹ ≤ a x ∧ a x ≤ n ∧ ‖f x‖ ≤ n
    obtain ⟨ha_le, hf_le, hinv⟩ := hmax
    refine ⟨?_, ha_le, hf_le⟩
    have hnpos := (inv_pos.mpr hax).trans_le hinv
    exact (inv_le_comm₀ hnpos hax).mpr hinv
  have hlim := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_l2Mask f hs hstay)
  have hb : ∀ᶠ n in atTop, ‖l2Mask f (hs n) - f‖ < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hnε, hn1⟩ := (hb.and (eventually_ge_atTop 1)).exists
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hn1)
  refine ⟨l2Mask f (hs n), (n : ℝ)⁻¹, n, inv_pos.mpr hnpos, hnε, ?_⟩
  filter_upwards [l2Mask_ae f (hs n)] with x hx
  rw [hx]
  by_cases hxn : x ∈ s n
  · rw [indicator_of_mem hxn]
    exact ⟨hxn.2.2, fun _ => ⟨hxn.1, hxn.2.1⟩⟩
  · rw [indicator_of_notMem hxn]
    exact ⟨by simp, fun h => (h rfl).elim⟩

/-- Uniform almost-everywhere control of a field difference gives norm
convergence of the corresponding L² classes on a finite measure space. -/
theorem tendsto_toLp_two_of_uniform_ae {I : Type*} {l : Filter I} [IsFiniteMeasure μ]
    {F : I → X → E} {f : X → E} (hF : ∀ t, MemLp (F t) 2 μ) (hf : MemLp f 2 μ)
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ᵐ x ∂μ, ‖F t x - f x‖ ≤ ε) :
    Tendsto (fun t => (hF t).toLp (F t)) l (𝓝 (hf.toLp f)) := by
  let c := (μ univ).toReal ^ ((2 : ℝ)⁻¹)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply Metric.tendsto_nhds.2
  intro ε hε
  let d := ε / (c + 1)
  have hd : 0 < d := div_pos hε (by linarith)
  filter_upwards [h d hd] with t ht
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  have hLp := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (f := F t - f) ((hF t).aestronglyMeasurable.sub hf.aestronglyMeasurable) ht
  have hpow : μ univ ^ ((2 : ℝ)⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
  have hReal : (eLpNorm (F t - f) 2 μ).toReal ≤ c * d := by
    have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top hpow ENNReal.ofReal_ne_top) hLp
    simpa only [c, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hd.le] using hbound
  refine hReal.trans_lt ?_
  calc
    c * d < (c + 1) * d := mul_lt_mul_of_pos_right (by linarith) hd
    _ = ε := by dsimp [d]; field_simp

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_l2Mask

#print axioms PLaplaceGenus.exists_l2_approx_separated_background

#print axioms PLaplaceGenus.l2MaskL_eq_zero_iff

#print axioms PLaplaceGenus.tendsto_toLp_two_of_uniform_ae

#print axioms PLaplaceGenus.norm_lpMaskL_rpow
