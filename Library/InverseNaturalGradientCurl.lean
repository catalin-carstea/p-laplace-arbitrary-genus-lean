import InverseNaturalGradientCutoff
import WeakDivergenceSobolevCutoff
import WeakDerivativeBoundedChain

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff Distributions Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

private theorem quarterTurn_trace_eq_zero_implies_symmetric (T : E →L[ℝ] E)
    (hT : (∑ i, ⟪e i, weakChartQuarterTurn (T (e i))⟫_ℝ) = 0) :
    ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
  have hmix : ⟪T (e 0), e 1⟫_ℝ = ⟪e 0, T (e 1)⟫_ℝ := by
    rw [Fin.sum_univ_two, weakChartQuarterTurn_apply, weakChartQuarterTurn_apply] at hT
    have h₀ : ⟪e 0, e 0⟫_ℝ = 1 := by simp
    have h₁ : ⟪e 1, e 1⟫_ℝ = 1 := by simp
    have h₀₁ : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.inner_eq_zero (by decide)
    have h₁₀ : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.inner_eq_zero (by decide)
    simp only [inner_sub_right, real_inner_smul_right, h₀, h₁, h₀₁, h₁₀, mul_one, mul_zero,
      sub_zero, zero_sub] at hT
    change -⟪e 1, T (e 0)⟫_ℝ + ⟪e 0, T (e 1)⟫_ℝ = 0 at hT
    calc
      ⟪T (e 0), e 1⟫_ℝ = ⟪e 1, T (e 0)⟫_ℝ := real_inner_comm _ _
      _ = _ := by linarith
  have hmix' : ⟪T (e 1), e 0⟫_ℝ = ⟪e 1, T (e 0)⟫_ℝ := by
    calc
      ⟪T (e 1), e 0⟫_ℝ = ⟪e 0, T (e 1)⟫_ℝ := real_inner_comm _ _
      _ = ⟪T (e 0), e 1⟫_ℝ := hmix.symm
      _ = _ := real_inner_comm _ _
  have hb (i j : Fin 2) : ⟪T (e i), e j⟫_ℝ = ⟪e i, T (e j)⟫_ℝ := by
    fin_cases i <;> fin_cases j
    · exact real_inner_comm _ _
    · exact hmix
    · exact hmix'
    · exact real_inner_comm _ _
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hSym : B = B.flip := by
    apply DFunLike.coe_injective
    apply congrArg (fun L : E →ₗ[ℝ] E →L[ℝ] ℝ => (L : E → E →L[ℝ] ℝ))
    apply e.toBasis.ext
    intro i
    apply DFunLike.coe_injective
    apply congrArg (fun L : E →ₗ[ℝ] ℝ => (L : E → ℝ))
    apply e.toBasis.ext
    intro j
    change ⟪T (e i), e j⟫_ℝ = ⟪T (e j), e i⟫_ℝ
    exact (hb i j).trans (real_inner_comm _ _)
  intro u v
  have hh : ⟪T u, v⟫_ℝ = ⟪T v, u⟫_ℝ :=
    congrArg (fun D : E →L[ℝ] E →L[ℝ] ℝ => D u v) hSym
  exact hh.trans (real_inner_comm _ _)

set_option maxHeartbeats 10000000 in
/-- At almost every noncritical point of a Sobolev gradient with an
L² weak natural-gradient differential, the differential obtained by
the inverse radial chain rule is symmetric. The proof tests the
original curl with Sobolev cutoffs of the natural gradient. -/
theorem ae_inverse_naturalGradient_differential_is_symmetric
    {Ω : Opens E} [IsFiniteMeasure ((Vol).restrict (Ω : Set E))]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (u : W1p Vol Ω p)
    {s : ℝ} (hs : -1 < s) {DN : E → E →L[ℝ] E}
    (hDN : HasWeakFDerivOn Vol Ω
      (fun x => radialGradientPower s (W1p.gradient u x)) DN)
    (hNp : MemLp (fun x => radialGradientPower s (W1p.gradient u x)) 2 ((Vol).restrict (Ω : Set E)))
    (hDp : MemLp DN 2 ((Vol).restrict (Ω : Set E))) :
    let N := fun x => radialGradientPower s (W1p.gradient u x)
    let b := (s + 1)⁻¹ - 1
    let T := fun x => (fderiv ℝ (radialGradientPower b) (N x)).comp (DN x)
    ∀ᵐ x ∂(Vol).restrict (Ω : Set E), N x ≠ 0 → ∀ v w, ⟪T x v, w⟫_ℝ = ⟪v, T x w⟫_ℝ := by
  intro N b T
  let ν := (Vol).restrict (Ω : Set E)
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let a := (W1p.gradient u : E → E)
  let J := fun x => weakChartQuarterTurn (a x)
  have ha₂ : MemLp a 2 ν := (Lp.memLp (W1p.gradient u)).mono_exponent hp
  have hJ : MemLp J 2 ν := weakChartQuarterTurn.comp_memLp' ha₂
  have hWeak (φ : 𝓓(Ω, ℝ)) :
      ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0 :=
    integral_weakChartQuarterTurn_gradient_test_eq_zero (W1p.hasWeakFDerivOn u) φ
  have hTrunc (n : ℕ) : ∀ᵐ x ∂ν, N x ∈ naturalGradientAnnulus n →
      (∑ i, ⟪e i, weakChartQuarterTurn (T x (e i))⟫_ℝ) = 0 := by
    let η := naturalGradientAnnulusMask (E := E) n
    let m := maskedInverseRadialGradient (E := E) b n
    let Dη := fun x => (fderiv ℝ η (N x)).comp (DN x)
    let Dm := fun x => (fderiv ℝ m (N x)).comp (DN x)
    have hη₁ : ContDiff ℝ 1 η := contDiff_naturalGradientAnnulusMask n
    have hηc : HasCompactSupport η := hasCompactSupport_naturalGradientAnnulusMask n
    obtain ⟨A, hA⟩ := (hηc.fderiv ℝ).exists_bound_of_continuous (hη₁.continuous_fderiv one_ne_zero)
    have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    have hηD : HasWeakFDerivOn Vol Ω (η ∘ N) Dη :=
      hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv hDN hη₁ (M := A.toNNReal)
        (fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hA x).trans (Real.le_coe_toNNReal _))
    obtain ⟨Aη, hAη⟩ := hηc.exists_bound_of_continuous hη₁.continuous
    have hη₂ : MemLp (η ∘ N) 2 ν :=
      MemLp.of_bound (hη₁.continuous.comp_aestronglyMeasurable hNp.aestronglyMeasurable)
        Aη (Eventually.of_forall fun x => hAη (N x))
    have hηD₂ : MemLp Dη 2 ν := by
      refine (hDp.norm.const_mul A).of_le ?_ (Eventually.of_forall fun x => ?_)
      · exact (ContinuousLinearMap.compL ℝ E E ℝ).continuous₂.comp_aestronglyMeasurable₂
          ((hη₁.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hNp.aestronglyMeasurable)
          hDp.aestronglyMeasurable
      · change ‖(fderiv ℝ η (N x)).comp (DN x)‖ ≤ ‖A * ‖DN x‖‖
        rw [Real.norm_of_nonneg (mul_nonneg hA₀ (norm_nonneg _))]
        exact ((fderiv ℝ η (N x)).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _))
    obtain ⟨χ, hχ, hχD⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hη₂ hηD₂ hηD
    have hm : ContDiff ℝ 1 m := contDiff_maskedInverseRadialGradient b n
    have hmc := (hasCompactSupport_maskedInverseRadialGradient (E := E) b n).fderiv ℝ
    obtain ⟨A', hA'⟩ := hmc.exists_bound_of_continuous (hm.continuous_fderiv one_ne_zero)
    have hmD : HasWeakFDerivOn Vol Ω (m ∘ N) Dm :=
      hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv hDN hm (M := A'.toNNReal)
        (fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hA' x).trans (Real.le_coe_toNNReal _))
    have hRot : HasWeakFDerivOn Vol Ω (fun x => W1p.value χ x • J x)
        (fun x => weakChartQuarterTurn.comp (Dm x)) := by
      apply (hmD.clm_comp weakChartQuarterTurn).congr_ae
      filter_upwards [hχ] with x hx
      change weakChartQuarterTurn (η (N x) • radialGradientPower b (N x)) = W1p.value χ x • J x
      rw [map_smul, hx, show radialGradientPower b (N x) = a x from radialGradientPower_inverse hs (a x)]
      rfl
    have h := ae_weakDivergence_sobolev_cutoff_of_flux_tests e hJ χ hWeak hRot
    filter_upwards [h, hχD] with x hx hxχ hNear
    have hη₀ : fderiv ℝ η (N x) = 0 := fderiv_naturalGradientAnnulusMask_eq_zero n hNear
    have hmEq : fderiv ℝ m (N x) = fderiv ℝ (radialGradientPower b) (N x) :=
      fderiv_maskedInverseRadialGradient_eq b n hNear
    rw [show (W1p.gradient χ : E → E) x = _ from hxχ,
      show Dη x = 0 by dsimp only [Dη]; rw [hη₀, ContinuousLinearMap.zero_comp],
      map_zero, inner_zero_right] at hx
    simpa only [Dm, T, hmEq, ContinuousLinearMap.comp_apply] using hx
  filter_upwards [ae_all_iff.2 hTrunc] with x hx hN
  obtain ⟨n, hn⟩ := (eventually_mem_naturalGradientAnnulus hN).exists
  exact quarterTurn_trace_eq_zero_implies_symmetric (T x) (hx n hn)

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_inverse_naturalGradient_differential_is_symmetric
