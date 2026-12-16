import WolffSobolevDerivNorm
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

noncomputable section

open MeasureTheory TauCeti TopologicalSpace Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Multiplication by a smooth coefficient with bounded first jet has a
uniform bound on the Sobolev orders used in differentiating the Wolff equation. -/
theorem exists_sobolev_mul_value_norm {a : E → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ x ∈ Ω, |a x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ a x‖ ≤ M) (k : ℕ) (hk : k ≤ 1)
    (v : Wkp μ Ω 2 k) :
    ∃ u : Wkp μ Ω 2 k, Wkp.value k u =ᵐ[μ.restrict Ω] (fun x => a x * Wkp.value k v x) ∧
      ‖u‖ ≤ 2 * M * ‖v‖ := by
  interval_cases k
  · let f (x : E) := a x * Wkp.value 0 v x
    have hfM : ∀ᵐ x ∂μ.restrict Ω, ‖f x‖ ≤ M * ‖Wkp.value 0 v x‖ := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      dsimp only [f]
      rw [norm_mul, Real.norm_eq_abs (a x)]
      exact mul_le_mul_of_nonneg_right (haM x hx) (norm_nonneg _)
    have hfMeas : AEStronglyMeasurable f (μ.restrict Ω) :=
      ha.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have hf : MemLp f 2 (μ.restrict Ω) := (Lp.memLp (Wkp.value 0 v)).of_le_mul hfMeas hfM
    refine ⟨hf.toLp f, ?_, ?_⟩
    · rw [Wkp.value_zero]
      exact hf.coeFn_toLp
    · have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfMeas hfM 2
      rw [← eLpNorm_congr_ae hf.coeFn_toLp, ← Lp.eNorm_def, ← Lp.eNorm_def] at h
      have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) h
      rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, toReal_eNorm,
        Wkp.value_zero] at hn
      apply hn.trans
      nlinarith [mul_nonneg hM (norm_nonneg v)]
  · let u : Wkp μ Ω 2 1 := W1p.contDiffSMul a ha hM haM hgradM v
    have hu : W1p.value u =ᵐ[μ.restrict Ω] fun x => a x • W1p.value v x :=
      W1p.value_contDiffSMul_ae ha hM haM hgradM v
    have hn := W1p.norm_contDiffSMul_le ha hM haM hgradM v
    refine ⟨u, ?_, ?_⟩
    · simpa only [Wkp.value_one, smul_eq_mul] using hu
    · exact hn

/-- Second-order multiplication on the weak graph, estimated using
the first-order product and coefficient jets. -/
theorem exists_sobolev_mul_orderTwo_value_norm {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) {a : E → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ x ∈ Ω, |a x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ a x‖ ≤ M)
    (hsecond : ∀ i x, x ∈ Ω → ‖∇ (fun y => fderiv ℝ a y (e i)) x‖ ≤ M)
    (v : Wkp μ Ω 2 2) :
    ∃ u : Wkp μ Ω 2 2, Wkp.value 2 u =ᵐ[μ.restrict Ω] (fun x => a x * Wkp.value 2 v x) ∧
      ‖u‖ ≤ (2 + 4 * (Fintype.card ι : ℝ)) * M * ‖v‖ := by
  let w := Wkp.lowerOrder 1 v
  let u : Wkp μ Ω 2 1 := W1p.contDiffSMul a ha hM haM hgradM w
  have hu : Wkp.value 1 u =ᵐ[μ.restrict Ω] fun x => a x * Wkp.value 2 v x := by
    rw [Wkp.value_one, Wkp.value_succ, Wkp.value_one]
    exact W1p.value_contDiffSMul_ae ha hM haM hgradM w
  have huN : ‖u‖ ≤ 2 * M * ‖v‖ :=
    (W1p.norm_contDiffSMul_le ha hM haM hgradM w).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 v) (by positivity))
  let a' (i : ι) (x : E) := fderiv ℝ a x (e i)
  have hA' (i : ι) : ContDiff ℝ ∞ (a' i) :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hA'M (i : ι) (x : E) (hx : x ∈ Ω) : |a' i x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ a x).le_opNorm (e i)).trans (by
      rw [e.norm_eq_one, mul_one, ← norm_gradient_eq_norm_fderiv]
      exact hgradM x hx)
  choose d hd hdN using fun i => exists_sobolev_lineDeriv_norm 1 v (e i)
  choose P hP hPN using fun i => exists_sobolev_mul_value_norm ha hM haM hgradM
    1 le_rfl (d i)
  choose Q hQ hQN using fun i => exists_sobolev_mul_value_norm (hA' i) hM
    (hA'M i) (hsecond i) 1 le_rfl w
  let D (i : ι) := P i + Q i
  have hD (i : ι) : HasWeakLineDerivOn μ Ω (Wkp.value 1 u) (Wkp.value 1 (D i)) (e i) := by
    rw [Wkp.value_one u]
    refine ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e i)).congr_ae_deriv ?_
    have hd' := hd i
    rw [Wkp.value_succ, Wkp.value_one] at hd'
    have h' := hd'.ae_eq ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (e i))
    filter_upwards [W1p.gradient_contDiffSMul_ae ha hM haM hgradM w, hP i, hQ i, h',
      Lp.coeFn_add (Wkp.value 1 (P i)) (Wkp.value 1 (Q i))] with x hx hpx hqx hdx hsum
    change ⟪W1p.gradient u x, e i⟫_ℝ = Wkp.value 1 (D i) x
    have hsum' : Wkp.value 1 (D i) x = Wkp.value 1 (P i) x + Wkp.value 1 (Q i) x := by
      have he : Wkp.value 1 (D i) = Wkp.value 1 (P i) + Wkp.value 1 (Q i) := Wkp.value_add 1 _ _
      rw [he]
      exact hsum
    rw [hx, hsum', hpx, hqx, hdx, Wkp.value_one w,
      inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, ← inner_gradient_left, a', innerSL_apply_apply]
    ring
  obtain ⟨U, hU, hUN⟩ := exists_Wkp_succ_from_basis_derivs e 0 u D hD
  have hValue : Wkp.value 2 U = Wkp.value 1 u := (Wkp.value_succ 1 U).trans (congrArg (Wkp.value 1) hU)
  refine ⟨U, hValue ▸ hu, ?_⟩
  have hTerm (i : ι) : ‖D i‖ ≤ 4 * M * ‖v‖ := by
    have hdi : ‖d i‖ ≤ ‖v‖ := by simpa only [e.norm_eq_one, one_mul] using hdN i
    have hp := (hPN i).trans (mul_le_mul_of_nonneg_left hdi (by positivity : 0 ≤ 2 * M))
    have hq := (hQN i).trans (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 v) (by positivity : 0 ≤ 2 * M))
    exact (norm_add_le _ _).trans (by linarith)
  calc
    _ ≤ 2 * M * ‖v‖ + ∑ _ : ι, 4 * M * ‖v‖ :=
      hUN.trans (add_le_add huN (Finset.sum_le_sum fun i _ => hTerm i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

#print axioms exists_sobolev_mul_value_norm
#print axioms exists_sobolev_mul_orderTwo_value_norm

end PLaplaceGenus.Wolff
