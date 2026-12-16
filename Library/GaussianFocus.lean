import GaussianFocusAverage
import GaussianLocalizationScaling

/-!
# Gaussian localization, focusing step and conclusion (Lemma 13, second half)

* `gaussian_focus_disk`: in a coordinate disk where `F = z^D`,
  `λ^{2/D} ∫_{|z|<r} exp(-λ²|F|²) J H dA → (∫ exp(-|w|^{2D}) dA) J(0) H(0)`.
* `gaussian_focus_chart_limit`: for a finite measure split into finitely many disjoint
  coordinate disks (given by a change-of-variables identity) and a remainder on which
  `|F| ≥ m > 0`, the scaled Gaussian integral tends to `C_D ∑ᵢ Jᵢ(0) G(φᵢ 0)`.
* `gaussian_focus_conclusion`, `gaussian_focus_weight_zero`: combined with the averaging
  step, the coefficient of the distinguished fiber point vanishes, i.e. `W p = 0`.
-/

open MeasureTheory Filter Topology Set Metric Function

namespace PLaplaceGenus

/-- **Focusing step (planar).** -/
theorem gaussian_focus_disk (D : ℕ) (hD : 1 ≤ D) {r : ℝ} (hr : 0 < r) (J : ℂ → ℝ)
    (H : ℂ → ℂ) (hJ : ContinuousOn J (closedBall 0 r)) (hH : ContinuousOn H (closedBall 0 r)) :
    Tendsto (fun lam : ℝ => lam ^ ((2 : ℝ) / D) •
        ∫ z in ball (0 : ℂ) r, Real.exp (-(lam ^ 2 * ‖z ^ D‖ ^ 2)) • (J z • H z))
      atTop (𝓝 ((∫ w : ℂ, Real.exp (-‖w‖ ^ (2 * D))) • (J 0 • H 0))) := by
  have h := gaussian_scaling_limit D hD hr (fun z => J z • H z) (hJ.smul hH)
  refine h.congr (fun lam => ?_)
  congr 2
  ext z
  rw [norm_pow, ← pow_mul, mul_comm D 2]

/-- **Chart decomposition limit.** `U i` are disjoint measurable pieces, each the image of a
coordinate disk `ball 0 (r i)` under `φ i` with density `J i` (expressed by the
change-of-variables identity `hchart`), on which `F ∘ φ i = w ^ D`; off the pieces
`|F| ≥ m > 0`. -/
theorem gaussian_focus_chart_limit {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    (μ : Measure Z) [IsFiniteMeasure μ] {F G : Z → ℂ} (hF : Measurable F) (hG : Measurable G)
    {C : ℝ} (hC : ∀ z, ‖G z‖ ≤ C) (D : ℕ) (hD : 1 ≤ D)
    (U : ι → Set Z) (hU : ∀ i, MeasurableSet (U i)) (hdisj : Pairwise (Disjoint on U))
    {m : ℝ} (hm : 0 < m) (hsep : ∀ z, z ∉ ⋃ i, U i → m ≤ ‖F z‖)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (φ : ι → ℂ → Z) (J : ι → ℂ → ℝ)
    (hchart : ∀ i (h : Z → ℂ), ∫ z in U i, h z ∂μ = ∫ w in ball (0 : ℂ) (r i), J i w • h (φ i w))
    (hFφ : ∀ i, ∀ w ∈ ball (0 : ℂ) (r i), F (φ i w) = w ^ D)
    (hJ : ∀ i, ContinuousOn (J i) (closedBall 0 (r i)))
    (hGφ : ∀ i, ContinuousOn (fun w => G (φ i w)) (closedBall 0 (r i))) :
    Tendsto (fun lam : ℝ => lam ^ ((2 : ℝ) / D) •
        ∫ z, Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z ∂μ)
      atTop (𝓝 ((∫ w : ℂ, Real.exp (-‖w‖ ^ (2 * D))) • ∑ i, J i 0 • G (φ i 0))) := by
  set f : ℝ → Z → ℂ := fun lam z => Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z with hf
  have hfint : ∀ lam, Integrable (f lam) μ := by
    intro lam
    refine Integrable.of_bound (C := C) ?_ (Eventually.of_forall fun z => ?_)
    · have : Measurable (f lam) := by simp only [hf]; fun_prop
      exact this.aestronglyMeasurable
    · simp only [hf]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg lam, sq_nonneg ‖F z‖,
          mul_nonneg (sq_nonneg lam) (sq_nonneg ‖F z‖)]
      calc _ ≤ 1 * ‖G z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ C := by rw [one_mul]; exact hC z
  have hUm : MeasurableSet (⋃ i, U i) := MeasurableSet.iUnion hU
  have hsplit : ∀ lam, ∫ z, f lam z ∂μ = (∑ i, ∫ w in ball (0 : ℂ) (r i),
      Real.exp (-(lam ^ 2 * ‖w ^ D‖ ^ 2)) • (J i w • G (φ i w)))
        + ∫ z in (⋃ i, U i)ᶜ, f lam z ∂μ := by
    intro lam
    rw [← integral_add_compl hUm (hfint lam), integral_iUnion_fintype hU hdisj
      (fun i => (hfint lam).integrableOn)]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hchart i (f lam)]
    refine setIntegral_congr_fun measurableSet_ball (fun w hw => ?_)
    simp only [hf]
    rw [hFφ i w hw, smul_comm]
  have hdisk : ∀ i, Tendsto (fun lam : ℝ => lam ^ ((2 : ℝ) / D) • ∫ w in ball (0 : ℂ) (r i),
      Real.exp (-(lam ^ 2 * ‖w ^ D‖ ^ 2)) • (J i w • G (φ i w))) atTop
      (𝓝 ((∫ w : ℂ, Real.exp (-‖w‖ ^ (2 * D))) • (J i 0 • G (φ i 0)))) :=
    fun i => gaussian_focus_disk D hD (hr i) (J i) (fun w => G (φ i w)) (hJ i) (hGφ i)
  have htail := gaussian_focus_tail (μ.restrict (⋃ i, U i)ᶜ) hC hm
    ((ae_restrict_iff' hUm.compl).2 (Eventually.of_forall fun z hz => hsep z hz)) ((2 : ℝ) / D)
  have hsum := (tendsto_finsetSum Finset.univ (fun i _ => hdisk i)).add htail
  rw [add_zero, ← Finset.smul_sum] at hsum
  refine hsum.congr (fun lam => ?_)
  simp only [hf] at hsplit
  rw [hsplit lam, smul_add, Finset.smul_sum]

/-- **Conclusion (abstract form).** Combining the averaging step and the chart limit: if the
fiber coefficients `G (φ i 0)` vanish except at `i₀`, where the density is positive, then
`G (φ i₀ 0) = 0`. -/
theorem gaussian_focus_conclusion {Z Y ι : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [Fintype ι]
    (μ : Measure Z) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {F G : Z → ℂ} {Fb Gb : Y → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFb : Measurable Fb) (hGb : Measurable Gb) {C Cb : ℝ}
    (hC : ∀ z, ‖G z‖ ≤ C) (hCb : ∀ y, ‖Gb y‖ ≤ Cb)
    {mb : ℝ} (hmb : 0 < mb) (hsepb : ∀ᵐ y ∂ν, mb ≤ ‖Fb y‖)
    (D : ℕ) (hD : 2 ≤ D) {K : ℝ}
    (hK : ∀ k : ℂ, k ≠ 0 → ‖k‖ ^ ((2 : ℝ) / D) * ‖gaussCorr μ F G ν Fb Gb k‖ ≤ K)
    (hlim : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ‖gaussCorr μ F G ν Fb Gb k‖)
      (Bornology.cobounded ℂ) (𝓝 0))
    (U : ι → Set Z) (hU : ∀ i, MeasurableSet (U i)) (hdisj : Pairwise (Disjoint on U))
    {m : ℝ} (hm : 0 < m) (hsep : ∀ z, z ∉ ⋃ i, U i → m ≤ ‖F z‖)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (φ : ι → ℂ → Z) (J : ι → ℂ → ℝ)
    (hchart : ∀ i (h : Z → ℂ), ∫ z in U i, h z ∂μ = ∫ w in ball (0 : ℂ) (r i), J i w • h (φ i w))
    (hFφ : ∀ i, ∀ w ∈ ball (0 : ℂ) (r i), F (φ i w) = w ^ D)
    (hJ : ∀ i, ContinuousOn (J i) (closedBall 0 (r i)))
    (hGφ : ∀ i, ContinuousOn (fun w => G (φ i w)) (closedBall 0 (r i)))
    (i₀ : ι) (hzero : ∀ i, i ≠ i₀ → G (φ i 0) = 0) (hJpos : 0 < J i₀ 0) :
    G (φ i₀ 0) = 0 := by
  have hD1 : 1 ≤ D := by omega
  have hs : (2 : ℝ) / D < 2 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h0 := gaussian_focus_average μ ν hF hG hFb hGb hC hCb hmb hsepb hs hK hlim
  have h1 := gaussian_focus_chart_limit μ hF hG hC D hD1 U hU hdisj hm hsep r hr φ J hchart hFφ
    hJ hGφ
  have heq := tendsto_nhds_unique h1 h0
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hzero i hi, smul_zero])
    (fun h => absurd (Finset.mem_univ i₀) h)] at heq
  have hc := integral_exp_neg_norm_pow_pos D hD1
  rcases smul_eq_zero.1 heq with h | h
  · exact absurd h hc.ne'
  rcases smul_eq_zero.1 h with h | h
  · exact absurd h hJpos.ne'
  · exact h

/-- **Lemma 13, chart form.** With `G = |a|² W`, `|a| = 1` at the distinguished fiber point
`p = φ i₀ 0` and `a = 0` at the other fiber points, the weight vanishes at `p`. -/
theorem gaussian_focus_weight_zero {Z Y ι : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [Fintype ι]
    (μ : Measure Z) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {F a W : Z → ℂ} {Fb Gb : Y → ℂ} (hF : Measurable F)
    (hG : Measurable (fun z => (‖a z‖ ^ 2 : ℂ) * W z))
    (hFb : Measurable Fb) (hGb : Measurable Gb) {C Cb : ℝ}
    (hC : ∀ z, ‖(‖a z‖ ^ 2 : ℂ) * W z‖ ≤ C) (hCb : ∀ y, ‖Gb y‖ ≤ Cb)
    {mb : ℝ} (hmb : 0 < mb) (hsepb : ∀ᵐ y ∂ν, mb ≤ ‖Fb y‖)
    (D : ℕ) (hD : 2 ≤ D) {K : ℝ}
    (hK : ∀ k : ℂ, k ≠ 0 → ‖k‖ ^ ((2 : ℝ) / D) *
      ‖gaussCorr μ F (fun z => (‖a z‖ ^ 2 : ℂ) * W z) ν Fb Gb k‖ ≤ K)
    (hlim : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) *
      ‖gaussCorr μ F (fun z => (‖a z‖ ^ 2 : ℂ) * W z) ν Fb Gb k‖)
      (Bornology.cobounded ℂ) (𝓝 0))
    (U : ι → Set Z) (hU : ∀ i, MeasurableSet (U i)) (hdisj : Pairwise (Disjoint on U))
    {m : ℝ} (hm : 0 < m) (hsep : ∀ z, z ∉ ⋃ i, U i → m ≤ ‖F z‖)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (φ : ι → ℂ → Z) (J : ι → ℂ → ℝ)
    (hchart : ∀ i (h : Z → ℂ), ∫ z in U i, h z ∂μ = ∫ w in ball (0 : ℂ) (r i), J i w • h (φ i w))
    (hFφ : ∀ i, ∀ w ∈ ball (0 : ℂ) (r i), F (φ i w) = w ^ D)
    (hJ : ∀ i, ContinuousOn (J i) (closedBall 0 (r i)))
    (hGφ : ∀ i, ContinuousOn (fun w => (‖a (φ i w)‖ ^ 2 : ℂ) * W (φ i w)) (closedBall 0 (r i)))
    (p : Z) (i₀ : ι) (hp : φ i₀ 0 = p) (hap : ‖a p‖ = 1)
    (hazero : ∀ i, i ≠ i₀ → a (φ i 0) = 0) (hJpos : 0 < J i₀ 0) :
    W p = 0 := by
  have h := gaussian_focus_conclusion μ ν hF hG hFb hGb hC hCb hmb hsepb D hD hK hlim U hU hdisj
    hm hsep r hr φ J hchart hFφ hJ hGφ i₀
    (fun i hi => by simp [hazero i hi]) hJpos
  rw [hp, hap] at h
  simpa using h

#print axioms gaussian_focus_disk
#print axioms gaussian_focus_chart_limit
#print axioms gaussian_focus_conclusion
#print axioms gaussian_focus_weight_zero

end PLaplaceGenus
