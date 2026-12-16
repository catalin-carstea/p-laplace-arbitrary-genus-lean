import WeightedSecondCore

/-!
# Lemma 7 inputs: the regularized quotients `α_ε` as `(0,1)`-forms

For chart families `d` (`∂̄A`, a `(1,1)`-form), `a` (`A`, a `(1,0)`-form) and a positive metric
weight `G` (`G = |dz|_g⁻²`, transforming by `|τ'|²`), the regularized quotients
`α_ε = d · conj a / (|a|² + ε² G)` form a `(0,1)`-form.

* `regularizedAlpha` : the family `i ↦ regularizedQuotient (d i ·) (a i ·) ε (G i ·)`.
* `regularizedAlpha_mem_formSpace` : the transformation law.
* `continuousOn_regularizedAlpha`, `contDiffOn_regularizedAlpha` : regularity.
* `regularizedAlpha_inputs` : all the hypotheses on `α n` of `weighted_gradient_bound_core`
  (`hαm`, `hαc`, `hαs`, `hαb`, `hαA` with `η n → 0`) for `α n = α_{1/(n+1)}`.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}

/-- The regularized quotients `α_ε = d · conj a / (|a|² + ε² G)` in every chart. -/
def regularizedAlpha (d a : ι → ℂ → ℂ) (G : ι → ℂ → ℝ) (ε : ℝ) : ι → ℂ → ℂ :=
  fun i z => regularizedQuotient (d i z) (a i z) ε (G i z)

/-- The metric weight `G` transforms like `|dz|⁻²`: `G i = (G j ∘ τ) |τ'|²`. -/
def WeightLaw (F : HolChartFamily Y ι) (G : ι → ℂ → ℝ) : Prop :=
  ∀ i j z, z ∈ F.overlap i j →
    G i z = G j (F.transition i j z) * ‖deriv (F.transition i j) z‖ ^ 2

theorem regularizedQuotient_law (d a T : ℂ) (ε G : ℝ) :
    regularizedQuotient (d * T * conj T) (a * T) ε (G * ‖T‖ ^ 2) =
      regularizedQuotient d a ε G * conj T := by
  by_cases hT : T = 0
  · subst hT; simp [regularizedQuotient]
  have hT2 : (‖T‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hTT : T * conj T = ((‖T‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold regularizedQuotient
  rw [norm_mul, map_mul]
  have hden : ((‖a‖ * ‖T‖) ^ 2 + ε ^ 2 * (G * ‖T‖ ^ 2) : ℝ) =
      ‖T‖ ^ 2 * (‖a‖ ^ 2 + ε ^ 2 * G) := by ring
  rw [hden]
  push_cast
  have hT2c : ((‖T‖ : ℂ)) ^ 2 ≠ 0 := by exact_mod_cast hT2
  have hTTc : T * conj T = (‖T‖ : ℂ) ^ 2 := by rw [hTT]; push_cast; ring
  by_cases hD : ((‖a‖ : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (G : ℂ)) = 0
  · rw [hD]; simp
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hT2c hD) hD]
  calc d * T * conj T * (conj a * conj T) * ((‖a‖ : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (G : ℂ))
      = (T * conj T) * (d * conj a * conj T) * ((‖a‖ : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (G : ℂ)) := by
        ring
    _ = d * conj a * conj T * ((‖T‖ : ℂ) ^ 2 * ((‖a‖ : ℂ) ^ 2 + (ε : ℂ) ^ 2 * (G : ℂ))) := by
        rw [hTTc]; ring

variable {F : HolChartFamily Y ι}

/-- **The regularized quotients form a `(0,1)`-form.** -/
theorem regularizedAlpha_mem_formSpace {d a : ι → ℂ → ℂ} {G : ι → ℂ → ℝ}
    (hd : d ∈ F.formSpace 1 1) (ha : a ∈ F.formSpace 1 0) (hG : WeightLaw F G) (ε : ℝ) :
    regularizedAlpha d a G ε ∈ F.formSpace 0 1 := by
  intro i j z hz
  have h1 := hd i j z hz
  have h2 := ha i j z hz
  have h3 := hG i j z hz
  simp only [pow_one, pow_zero, mul_one] at h1 h2 ⊢
  simp only [regularizedAlpha]
  rw [h1, h2, h3, regularizedQuotient_law]

theorem continuousOn_regularizedAlpha {d a : ι → ℂ → ℂ} {G : ι → ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {i : ι} {S : Set ℂ} (hd : ContinuousOn (d i) S) (ha : ContinuousOn (a i) S)
    (hG : ContinuousOn (G i) S) (hG0 : ∀ z ∈ S, 0 < G i z) :
    ContinuousOn (regularizedAlpha d a G ε i) S := by
  have hden : ContinuousOn (fun z => ‖a i z‖ ^ 2 + ε ^ 2 * G i z) S :=
    (ha.norm.pow 2).add (continuousOn_const.mul hG)
  have hden' : ContinuousOn (fun z => (((‖a i z‖ ^ 2 + ε ^ 2 * G i z : ℝ)) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn hden
  refine (hd.mul (Complex.continuous_conj.comp_continuousOn ha)).div hden' fun z hz => ?_
  have := regularizedQuotient_denom_pos (a := a i z) hε (hG0 z hz)
  exact_mod_cast this.ne'

theorem contDiffOn_regularizedAlpha {d a : ι → ℂ → ℂ} {G : ι → ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {i : ι} {S : Set ℂ} (hd : ContDiffOn ℝ 1 (d i) S) (ha : ContDiffOn ℝ 1 (a i) S)
    (hG : ContDiffOn ℝ 1 (G i) S) (hG0 : ∀ z ∈ S, 0 < G i z) :
    ContDiffOn ℝ 1 (regularizedAlpha d a G ε i) S := by
  have hden : ContDiffOn ℝ 1 (fun z => ‖a i z‖ ^ 2 + ε ^ 2 * G i z) S :=
    ((contDiff_norm_sq ℝ).comp_contDiffOn ha).add (contDiffOn_const.mul hG)
  have hinv : ContDiffOn ℝ 1 (fun z => (‖a i z‖ ^ 2 + ε ^ 2 * G i z)⁻¹) S :=
    hden.inv fun z hz => (regularizedQuotient_denom_pos (a := a i z) hε (hG0 z hz)).ne'
  have hinvC : ContDiffOn ℝ 1
      (fun z => (((‖a i z‖ ^ 2 + ε ^ 2 * G i z)⁻¹ : ℝ) : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hinv
  have hconj : ContDiffOn ℝ 1 (fun z => conj (a i z)) S :=
    Complex.conjCLE.contDiff.comp_contDiffOn ha
  have he : regularizedAlpha d a G ε i =
      fun z => d i z * conj (a i z) * (((‖a i z‖ ^ 2 + ε ^ 2 * G i z)⁻¹ : ℝ) : ℂ) := by
    funext z
    simp only [regularizedAlpha, regularizedQuotient, div_eq_mul_inv]
    push_cast
    ring
  rw [he]
  exact (hd.mul hconj).mul hinvC

/-- **The `α`-hypotheses of Lemma 7 from the regularized quotients.** Let `d` (`∂̄A`), `a` (`A`)
and `G` satisfy the transformation laws, be continuous on the core slices of `X` and `C¹` on the
interior slices, with `0 < G ≤ Gmax` and `‖d‖ ≤ c ‖a‖` on the core slices (respectively `G > 0` on
the interior slices). For `α n = α_{1/(n+1)}`, all hypotheses on `α` of
`weighted_gradient_bound_core` hold with `η n = c (1/(n+1)) √Gmax / 2 → 0`, and
`‖d - α n a‖ ≤ η n` on the core slices. -/
theorem regularizedAlpha_inputs {X : Set Y} {d a : ι → ℂ → ℂ} {G : ι → ℂ → ℝ}
    (hd : d ∈ F.formSpace 1 1) (ha : a ∈ F.formSpace 1 0) (hG : WeightLaw F G)
    (hdc : ∀ i, ContinuousOn (d i) (F.coreSlice X i))
    (hac : ∀ i, ContinuousOn (a i) (F.coreSlice X i))
    (hGc : ∀ i, ContinuousOn (G i) (F.coreSlice X i))
    (hds : ∀ i, ContDiffOn ℝ 1 (d i) (F.interiorSlice X i))
    (has : ∀ i, ContDiffOn ℝ 1 (a i) (F.interiorSlice X i))
    (hGs : ∀ i, ContDiffOn ℝ 1 (G i) (F.interiorSlice X i))
    (hG0 : ∀ i, ∀ z ∈ F.coreSlice X i, 0 < G i z)
    (hG0' : ∀ i, ∀ z ∈ F.interiorSlice X i, 0 < G i z)
    {Gmax : ℝ} (hGmax : ∀ i, ∀ z ∈ F.coreSlice X i, G i z ≤ Gmax)
    {c : ℝ} (hc : 0 ≤ c) (hda : ∀ i, ∀ z ∈ F.coreSlice X i, ‖d i z‖ ≤ c * ‖a i z‖) :
    let α : ℕ → ι → ℂ → ℂ := fun n => regularizedAlpha d a G (1 / ((n : ℝ) + 1))
    (∀ n, α n ∈ F.formSpace 0 1) ∧
    (∀ n i, ContinuousOn (α n i) (F.coreSlice X i)) ∧
    (∀ n i, ContDiffOn ℝ 1 (α n i) (F.interiorSlice X i)) ∧
    (∀ n i, ∀ z ∈ F.coreSlice X i, ‖α n i z‖ ≤ c) ∧
    Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1)) * Real.sqrt Gmax / 2) atTop (𝓝 0) ∧
    (∀ n i, ∀ z ∈ F.coreSlice X i,
      ‖d i z - α n i z * a i z‖ ≤ c * (1 / ((n : ℝ) + 1)) * Real.sqrt Gmax / 2) := by
  intro α
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine ⟨fun n => regularizedAlpha_mem_formSpace hd ha hG _,
    fun n i => continuousOn_regularizedAlpha (hε n) (hdc i) (hac i) (hGc i) (hG0 i),
    fun n i => contDiffOn_regularizedAlpha (hε n) (hds i) (has i) (hGs i) (hG0' i),
    fun n i z hz => norm_regularizedQuotient_le hc (hε n) (hG0 i z hz) (hda i z hz),
    tendsto_regularizedError tendsto_one_div_add_atTop_nhds_zero_nat c Gmax,
    fun n i z hz => norm_sub_regularizedQuotient_mul_le_of_le hc (hε n) (hG0 i z hz)
      (hGmax i z hz) (hda i z hz)⟩

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.regularizedQuotient_law
#print axioms PLaplaceGenus.HolChartFamily.regularizedAlpha_mem_formSpace
#print axioms PLaplaceGenus.HolChartFamily.continuousOn_regularizedAlpha
#print axioms PLaplaceGenus.HolChartFamily.contDiffOn_regularizedAlpha
#print axioms PLaplaceGenus.HolChartFamily.regularizedAlpha_inputs
