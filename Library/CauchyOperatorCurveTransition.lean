import CauchyOperatorCurveRestriction

/-!
# Transporting chord-arc curves through chart transitions

* `exists_biLipschitzOn_of_hasStrictDerivAt` : an injective map with nonvanishing continuous strict
  derivative on a compact set `K ⊆ ℂ` is bi-Lipschitz on `K`.
* `HolChartFamily.transportParam` : for a curve `γ` on `[a, b]` in the target of chart `j` and a
  compact `K ⊆ target i`, the compact parameter set of those `t` with `γ t ∈ overlap j i` and
  `transition j i (γ t) ∈ K`.
* `HolChartFamily.chordArcOn_transition_comp` : the transported curve `transition j i ∘ γ` is
  chord-arc and Lipschitz on that parameter set; `HolChartFamily.goodCurve_transport` : its
  measurable modification is a `GoodCurve`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ENNReal NNReal

noncomputable section

namespace PLaplaceGenus

/-- **Bi-Lipschitz on compacts**: an injective map with nonvanishing continuous strict derivative
on a compact set is bi-Lipschitz there. -/
theorem exists_biLipschitzOn_of_hasStrictDerivAt {τ : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hinj : InjOn τ K) (hd : ∀ z ∈ K, HasStrictDerivAt τ (deriv τ z) z)
    (hd0 : ∀ z ∈ K, deriv τ z ≠ 0) (hdc : ContinuousOn (deriv τ) K) :
    ∃ m L : ℝ, 0 < m ∧ 0 ≤ L ∧ ∀ a ∈ K, ∀ b ∈ K,
      m * ‖a - b‖ ≤ ‖τ a - τ b‖ ∧ ‖τ a - τ b‖ ≤ L * ‖a - b‖ := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, 0, one_pos, le_rfl, fun a ha => by rw [hKe] at ha; exact absurd ha (notMem_empty a)⟩
  -- uniform bounds for the derivative
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hdc.norm
  obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hKne hdc.norm
  set m₀ := ‖deriv τ z₀‖ with hm₀
  set M₀ := ‖deriv τ z₁‖ with hM₀
  have hm₀0 : 0 < m₀ := norm_pos_iff.2 (hd0 z₀ hz₀)
  -- local two-sided estimates
  have hloc : ∀ z : K, ∃ r > 0, ∀ a ∈ ball (z : ℂ) r, ∀ b ∈ ball (z : ℂ) r,
      m₀ / 2 * ‖a - b‖ ≤ ‖τ a - τ b‖ ∧ ‖τ a - τ b‖ ≤ 3 * M₀ / 2 * ‖a - b‖ := by
    rintro ⟨z, hz⟩
    have hdz : 0 < ‖deriv τ z‖ := norm_pos_iff.2 (hd0 z hz)
    obtain ⟨s, hs, happrox⟩ := (hd z hz).hasStrictFDerivAt.approximates_deriv_on_nhds
      (c := ‖deriv τ z‖₊ / 2) (Or.inr (div_pos (nnNorm_pos.2 (hd0 z hz)) two_pos))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨r, hr, fun a ha b hb => ?_⟩
    have h := happrox a (hrs ha) b (hrs hb)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat] at h
    have h1 : ‖deriv τ z‖ ≤ M₀ := hmax hz
    have h2 : m₀ ≤ ‖deriv τ z‖ := hmin hz
    have hlin : ‖(a - b) * deriv τ z‖ = ‖deriv τ z‖ * ‖a - b‖ := by rw [norm_mul, mul_comm]
    have hab0 := norm_nonneg (a - b)
    constructor
    · have := norm_sub_norm_le ((a - b) * deriv τ z) (τ a - τ b)
      have h3 : ‖(a - b) * deriv τ z - (τ a - τ b)‖ = ‖τ a - τ b - (a - b) * deriv τ z‖ :=
        norm_sub_rev _ _
      rw [hlin, h3] at this
      nlinarith
    · have h4 : ‖τ a - τ b‖ ≤ ‖(a - b) * deriv τ z‖ + ‖τ a - τ b - (a - b) * deriv τ z‖ := by
        calc ‖τ a - τ b‖ = ‖(a - b) * deriv τ z + (τ a - τ b - (a - b) * deriv τ z)‖ := by
              ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [hlin] at h4
      nlinarith
  choose r hr hrb using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun z : K => ball (z : ℂ) (r z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩)
  -- bounds on `K`
  have hτc : ContinuousOn τ K := fun z hz =>
    (hd z hz).hasDerivAt.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨Bτ, hBτ⟩ := hK.exists_bound_of_continuousOn hτc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ hz₀)
  have hBτ0 : 0 ≤ Bτ := (norm_nonneg _).trans (hBτ z₀ hz₀)
  -- far pairs
  set S : Set (ℂ × ℂ) := (K ×ˢ K) ∩ {p | δ ≤ ‖p.1 - p.2‖} with hS
  have hSc : IsCompact S := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  obtain ⟨m₁, hm₁, hfar⟩ : ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ p ∈ S, m₁ ≤ ‖τ p.1 - τ p.2‖ := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, one_pos, fun p hp => by rw [hSe] at hp; exact absurd hp (notMem_empty p)⟩
    have hcont : ContinuousOn (fun p : ℂ × ℂ => ‖τ p.1 - τ p.2‖) S :=
      ((hτc.comp continuousOn_fst fun p (hp : p ∈ S) => hp.1.1).sub
        (hτc.comp continuousOn_snd fun p (hp : p ∈ S) => hp.1.2)).norm
    obtain ⟨p₀, hp₀, hpmin⟩ := hSc.exists_isMinOn hSne hcont
    refine ⟨‖τ p₀.1 - τ p₀.2‖, ?_, fun p hp => hpmin hp⟩
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := hinj hp₀.1.1 hp₀.1.2 h
    have h2 : δ ≤ ‖p₀.1 - p₀.2‖ := hp₀.2
    rw [this, sub_self, norm_zero] at h2
    linarith
  refine ⟨min (m₀ / 2) (m₁ / (2 * B + 1)), max (3 * M₀ / 2) (2 * Bτ / δ),
    lt_min (by positivity) (by positivity), le_max_of_le_right (by positivity),
    fun a ha b hb => ?_⟩
  have hab0 := norm_nonneg (a - b)
  by_cases hnear : ‖a - b‖ < δ
  · obtain ⟨z, hz⟩ := hleb a ha
    have hb' : b ∈ ball (z : ℂ) (r z) := hz (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hnear)
    have ha' : a ∈ ball (z : ℂ) (r z) := hz (mem_ball_self hδ)
    obtain ⟨h1, h2⟩ := hrb z a ha' b hb'
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hab0).trans h1
    · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hab0)
  · have hfar' : δ ≤ ‖a - b‖ := not_lt.1 hnear
    have h1 := hfar (a, b) ⟨⟨ha, hb⟩, hfar'⟩
    have hdiam : ‖a - b‖ ≤ 2 * B := by
      calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB a ha) (hB b hb)
        _ = 2 * B := by ring
    constructor
    · calc min (m₀ / 2) (m₁ / (2 * B + 1)) * ‖a - b‖ ≤ m₁ / (2 * B + 1) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hab0
        _ ≤ m₁ / (2 * B + 1) * (2 * B + 1) := by gcongr; linarith
        _ = m₁ := by field_simp
        _ ≤ ‖τ a - τ b‖ := h1
    · calc ‖τ a - τ b‖ ≤ ‖τ a‖ + ‖τ b‖ := norm_sub_le _ _
        _ ≤ Bτ + Bτ := add_le_add (hBτ a ha) (hBτ b hb)
        _ = 2 * Bτ / δ * δ := by field_simp; ring
        _ ≤ 2 * Bτ / δ * ‖a - b‖ := by gcongr
        _ ≤ max (3 * M₀ / 2) (2 * Bτ / δ) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hab0

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-- The parameters `t ∈ [a, b]` at which `γ t`, read in chart `j`, lies in the image of `K` under
chart `i`. -/
def transportParam (j i : ι) (γ : ℝ → ℂ) (a b : ℝ) (K : Set ℂ) : Set ℝ :=
  Icc a b ∩ (fun t => (F.chart j).symm (γ t)) ⁻¹' ((F.chart i).symm '' K)

variable {F}

theorem mem_overlap_of_mem_transportParam {j i : ι} {γ : ℝ → ℂ} {a b : ℝ} {K : Set ℂ}
    (hγ : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) (hK : K ⊆ (F.chart i).target) {t : ℝ}
    (ht : t ∈ F.transportParam j i γ a b K) :
    γ t ∈ F.overlap j i ∧ F.transition j i (γ t) ∈ K := by
  obtain ⟨htI, w, hwK, hw⟩ := ht
  have hw : (F.chart i).symm w = (F.chart j).symm (γ t) := hw
  have hws : (F.chart i).symm w ∈ (F.chart i).source := (F.chart i).map_target (hK hwK)
  have hov : γ t ∈ F.overlap j i := ⟨hγ t htI, by simp only [mem_preimage]; rw [← hw]; exact hws⟩
  refine ⟨hov, ?_⟩
  simp only [transition]
  rw [← hw, (F.chart i).right_inv (hK hwK)]
  exact hwK

theorem mem_transportParam_of_mem_overlap {j i : ι} {γ : ℝ → ℂ} {a b : ℝ} {K : Set ℂ} {t : ℝ}
    (ht : t ∈ Icc a b) (hov : γ t ∈ F.overlap j i) (hK : F.transition j i (γ t) ∈ K) :
    t ∈ F.transportParam j i γ a b K :=
  ⟨ht, F.transition j i (γ t), hK, F.symm_transition hov⟩

theorem isCompact_transportParam [T2Space Y] {j i : ι} {γ : ℝ → ℂ} {a b : ℝ} {K : Set ℂ}
    (hγc : ContinuousOn γ (Icc a b)) (hγ : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target)
    (hKc : IsCompact K) (hK : K ⊆ (F.chart i).target) :
    IsCompact (F.transportParam j i γ a b K) := by
  have hC : IsCompact ((F.chart i).symm '' K) :=
    hKc.image_of_continuousOn ((F.chart i).continuousOn_symm.mono hK)
  have hcont : ContinuousOn (fun t => (F.chart j).symm (γ t)) (Icc a b) :=
    (F.chart j).continuousOn_symm.comp hγc fun t ht => hγ t ht
  exact isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hC.isClosed) inter_subset_left

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- **The transported curve is chord-arc**: `transition j i ∘ γ` is chord-arc and Lipschitz on the
compact parameter set. -/
theorem chordArcOn_transition_comp [T2Space Y] {j i : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} {K : Set ℂ}
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγc : ContinuousOn γ (Icc a b))
    (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) (hKc : IsCompact K)
    (hK : K ⊆ (F.chart i).target) :
    ∃ κ' Λ' : ℝ, ChordArcOn (fun t => F.transition j i (γ t))
      (F.transportParam j i γ a b K) κ' Λ' := by
  set E := F.transportParam j i γ a b K with hE
  have hEc : IsCompact E := isCompact_transportParam hγc hγt hKc hK
  have hEI : E ⊆ Icc a b := inter_subset_left
  have hEo : ∀ t ∈ E, γ t ∈ F.overlap j i := fun t ht =>
    (mem_overlap_of_mem_transportParam hγt hK ht).1
  set K' := γ '' E with hK'
  have hK'c : IsCompact K' := hEc.image_of_continuousOn (hγc.mono hEI)
  have hK'o : K' ⊆ F.overlap j i := by rintro _ ⟨t, ht, rfl⟩; exact hEo t ht
  have hstrict : ∀ z ∈ K', HasStrictDerivAt (F.transition j i) (deriv (F.transition j i) z) z := by
    intro z hz
    have h : ContDiffAt ℂ 1 (F.transition j i) z :=
      ((F.differentiableOn_transition j i).contDiffOn (F.isOpen_overlap j i) (n := 1)).contDiffAt
        ((F.isOpen_overlap j i).mem_nhds (hK'o hz))
    exact h.hasStrictDerivAt_deriv one_ne_zero
  obtain ⟨m, L, hm, hL, hbi⟩ := exists_biLipschitzOn_of_hasStrictDerivAt hK'c
    (injOn_transition.mono hK'o) hstrict (fun z hz => coi_deriv_transition_ne_zero (hK'o hz))
    ((continuousOn_deriv_transition i j).mono hK'o)
  refine ⟨m * κ, L * Λ, mul_pos hm hγ.pos, fun s hs t ht => ?_, fun s hs t ht => ?_⟩
  · have h1 := (hbi (γ s) ⟨s, hs, rfl⟩ (γ t) ⟨t, ht, rfl⟩).1
    have h2 := hγ.lower s (hEI hs) t (hEI ht)
    calc m * κ * |s - t| = m * (κ * |s - t|) := by ring
      _ ≤ m * ‖γ s - γ t‖ := by gcongr
      _ ≤ _ := h1
  · have h1 := (hbi (γ s) ⟨s, hs, rfl⟩ (γ t) ⟨t, ht, rfl⟩).2
    have h2 := hγ.upper s (hEI hs) t (hEI ht)
    calc ‖F.transition j i (γ s) - F.transition j i (γ t)‖ ≤ L * ‖γ s - γ t‖ := h1
      _ ≤ L * (Λ * |s - t|) := by gcongr
      _ = L * Λ * |s - t| := by ring

open Classical in
/-- **The transported curve is good**: its measurable modification (by `0` off the parameter set)
is a `GoodCurve` on the parameter set. -/
theorem goodCurve_transport [T2Space Y] {j i : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} {K : Set ℂ}
    (hab : a ≤ b) (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγc : ContinuousOn γ (Icc a b))
    (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) (hKc : IsCompact K)
    (hK : K ⊆ (F.chart i).target) :
    GoodCurve ((F.transportParam j i γ a b K).piecewise (fun t => F.transition j i (γ t)) 0)
      (F.transportParam j i γ a b K) := by
  have hEc : IsCompact (F.transportParam j i γ a b K) := isCompact_transportParam hγc hγt hKc hK
  have hEI : F.transportParam j i γ a b K ⊆ Icc a b := inter_subset_left
  have hEo : ∀ t ∈ F.transportParam j i γ a b K,
      γ t ∈ F.overlap j i ∧ F.transition j i (γ t) ∈ K := fun t ht =>
    mem_overlap_of_mem_transportParam hγt hK ht
  have hcont : ContinuousOn (fun t => F.transition j i (γ t)) (F.transportParam j i γ a b K) :=
    (continuousOn_transition i j).comp (hγc.mono hEI) fun t ht => (hEo t ht).1
  obtain ⟨κ', Λ', hca⟩ := chordArcOn_transition_comp hγ hγc hγt hKc hK
  obtain ⟨BK, hBK⟩ := hKc.exists_bound_of_continuousOn continuousOn_id
  refine ⟨hcont.measurable_piecewise continuousOn_const hEc.measurableSet, hEc.measurableSet,
    ⟨κ', Λ', hca.congr fun t ht => by simp [ht]⟩, ⟨a, b, hab, hEI⟩, ⟨BK, fun t ht => ?_⟩⟩
  rw [piecewise_eq_of_mem _ _ _ ht]
  exact hBK _ (hEo t ht).2

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_biLipschitzOn_of_hasStrictDerivAt
#print axioms PLaplaceGenus.HolChartFamily.chordArcOn_transition_comp
#print axioms PLaplaceGenus.HolChartFamily.goodCurve_transport
