import LocalLiftedFluxDifference
import LiftedNaturalGradientEnergy
import VectorLineDifferenceCriterion
import FactoredGradientFluxDifference
import LocalSobolevTranslationBounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Function.L2Space

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V D Ω : Opens E}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_sq_cutoff {η : E → ℝ} (hη : ContDiff ℝ (∞ : ℕ∞ω) η) (x : E) :
    ∇ (fun y => (η y)^2) x = (2 * η x) • ∇ η x := by
  have hx := ((hη.differentiable (by simp)) x).hasFDerivAt.pow 2
  simp only [gradient, hx.fderiv, Nat.reduceSub, pow_one, two_nsmul, ← two_mul, map_smul]

set_option maxHeartbeats 5500000 in
/-- An actual weak solution on a flat domain gains one tangential L²
natural-gradient derivative with a zero-trace lift remainder. The equation is only used
on a patch containing the cutoff and its small tangent translates. -/
theorem exists_weakLineDerivOn_naturalGradient_of_local_lifted_weakFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate (ENNReal.ofReal p)]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {v : E} (hv : ‖v‖ = 1) (hUV : U ≤ Ω)
    (hshift : ∀ t : ℝ, MapsTo (· + t • v) Ω Ω)
    (hback : ∀ (t : ℝ) x, x + t • v ∈ Ω → x ∈ Ω)
    {L : E → E →L[ℝ] E} {m M Λ : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hL : ∀ x ∈ Ω, ‖L x‖ ≤ M ∧ ∀ z : E, m * ‖z‖ ≤ ‖L x z‖)
    (hLL : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖L y - L x‖ ≤ Λ * ‖y - x‖)
    (u lift : W1p μ Ω (ENNReal.ofReal p))
    (hz : u - lift ∈ w1p0Submodule μ Ω (ENNReal.ofReal p))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηU : ∀ x ∈ U, η x = 1)
    {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖∇ η x‖ ≤ B)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hEnergy : ∀ᶠ t in 𝓝[>] (0 : ℝ), let ν := μ.restrict (Ω : Set E)
      let d := fun x => t⁻¹ * (W1p.value (u-lift) (x+t•v) - W1p.value (u-lift) x)
      let ℓ := fun x => t⁻¹ • (W1p.gradient lift (x+t•v) - W1p.gradient lift x)
      let R := fun x => ‖W1p.gradient u x‖ + ‖W1p.gradient u (x+t•v)‖
      MemLp d (ENNReal.ofReal p) ν ∧ MemLp ℓ (ENNReal.ofReal p) ν ∧
        (∫ x, |d x| ^ p ∂ν) ≤ Q ∧ (∫ x, ‖ℓ x‖ ^ p ∂ν) ≤ Q ∧
        (∫ x, R x ^ p ∂ν) ≤ Q)
    (hJ : MemLp (fun x => factoredGradientFlux (p - 2) (L x) (W1p.gradient u x)) q
      (μ.restrict (Ω : Set E)))
    (hD : D ≤ Ω) (hV : V ≤ D)
    (hηV : tsupport η ∩ (Ω : Set E) ⊆ V)
    (htV : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • v) V D)
    (hweak : ∀ φ : 𝓓(D, ℝ), ∫ x in (D : Set E),
      ⟪factoredGradientFlux (p - 2) (L x) (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0) :
    let N := fun x => radialGradientPower ((p - 2) / 2) (W1p.gradient u x)
    ∃ DN : E → E, HasWeakLineDerivOn μ U N DN v ∧
      MemLp N 2 (μ.restrict (U : Set E)) ∧ MemLp DN 2 (μ.restrict (U : Set E)) := by
  intro N
  let P := ENNReal.ofReal p
  have hp₀ : P ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hpTop : P ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpR : P.toReal = p := ENNReal.toReal_ofReal (by linarith)
  let s := (p - 2) / 2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hnc := continuous_radialGradientPower (E := E) (by linarith : -1 < s)
  let J := fun x => factoredGradientFlux (p - 2) (L x) (W1p.gradient u x)
  let a := (W1p.gradient u : E → E)
  let ν := μ.restrict (Ω : Set E)
  let νU := μ.restrict (U : Set E)
  have hνUV : νU ≤ ν := Measure.restrict_mono_set _ hUV
  let ψ := fun x => (η x)^2
  have hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ := hη.pow 2
  have hψc : HasCompactSupport ψ := by
    apply hηc.of_isClosed_subset isClosed_closure
    exact closure_mono fun x hx h => hx (by simp [ψ, h])
  have hψV : tsupport ψ ∩ (Ω : Set E) ⊆ V := by
    have hsub : tsupport ψ ⊆ tsupport η := closure_mono fun x hx h => hx (by simp [ψ, h])
    exact fun _ hx => hηV ⟨hsub hx.1, hx.2⟩
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨B', hB', hψB', hgψB'⟩ := hψ₁.exists_abs_le_and_norm_gradient_le hψc
  have hgrad : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hη.continuous_fderiv (by simp))
  obtain ⟨c, C, hc, hC, hCoerc⟩ := exists_factoredGradientFlux_difference_constants
    (E := E) hp hm hM hΛ
  let A₁ := (1 + s)^2 * (4 * C^2 / c + 2 * C)
  let A₂ := (4 + B^2) * Q + B^2 * Q + 2 * Q
  let G := A₁ * A₂
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hG : 0 ≤ G := by dsimp [G, A₂]; positivity
  have hvar : MemLp a P ν := Lp.memLp (W1p.gradient u)
  have hNsq (x : E) : ‖N x‖ ^ (2 : ℕ) = ‖a x‖ ^ p := by
    change ‖radialGradientPower s (a x)‖ ^ (2 : ℕ) = _
    rw [norm_radialGradientPower_of_neg_one_lt (by linarith : -1 < s),
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [s]
    ring
  have hN : MemLp N 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (hnc.comp_aestronglyMeasurable hvar.aestronglyMeasurable)).2
    change Integrable (fun x => ‖N x‖ ^ (2 : ℕ)) ν
    simp_rw [hNsq, ← hpR]
    exact memLp_one_iff_integrable.1 (hvar.norm_rpow hp₀ hpTop)
  have hN₀ := hN.mono_measure hνUV
  have hSteps : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => t⁻¹ • (N (x + t • v) - N x)) νU ∧
      eLpNorm (fun x => t⁻¹ • (N (x + t • v) - N x)) 2 νU ≤
        ENNReal.ofReal (Real.sqrt (2 * G / c)) := by
    filter_upwards [hEnergy, self_mem_nhdsWithin, htV] with t ht htI htVD
    have ht₀ : 0 < t := htI
    let H := t • v
    have hh : MapsTo (· + H) Ω Ω := hshift t
    let W := fun x => a (x + H)
    let d := fun x => t⁻¹ * (W1p.value (u-lift) (x + H) - W1p.value (u-lift) x)
    let ℓ := fun x => t⁻¹ • (W1p.gradient lift (x + H) - W1p.gradient lift x)
    let R := fun x => ‖a x‖ + ‖W x‖
    let F := fun x => J (x + H) - J x
    let Nη := fun x => η x • (N (x + H) - N x)
    let Z := fun x => t⁻¹ • (N (x + H) - N x)
    have hW : MemLp W P ν := (Lp.memLp (W1p.gradient u)).comp_add_right_restrict_of_mapsTo hh
    obtain ⟨hd, hℓ, hdE, hℓE, hRE⟩ := ht
    have hR : MemLp R P ν := hvar.norm.add hW.norm
    have hbound : ∀ᵐ x ∂ν,
        let D := ‖a x‖ + ‖W x‖
        let B := D ^ ((p - 2) / 2)
        let X := B * ‖W x - a x‖
        let Y := t * D ^ (p / 2)
        c * X^2 - C * X * Y ≤ ⟪F x, W x - a x⟫_ℝ ∧ ‖F x‖ ≤ C * B * (X + Y) := by
      filter_upwards [ae_restrict_mem (μ := μ) Ω.isOpen.measurableSet] with x hx
      have hnorm : ‖x + H - x‖ = t := by
        rw [add_comm x H, add_sub_cancel_right]
        simp only [H, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀, hv, mul_one]
      exact hCoerc (L x) (L (x + H)) (a x) (W x) ht₀.le (hL x hx).1
        (hL _ (hh hx)).1 (hL _ (hh hx)).2 (hnorm ▸ hLL x hx _ (hh hx))
    have hTest := integrable_inner_localWeakFlux_gradient_cutoff_lifted_difference hh (hback t)
      u lift hz hJ hD hV htVD hweak hψ hψV hB' (fun x _ => hψB' x) (fun x _ => hgψB' x)
    let I := fun x => (η x)^2 * ⟪F x, (W x - a x) - t • ℓ x⟫_ℝ + 2 * η x * (t * d x) * ⟪F x, ∇ η x⟫_ℝ
    have hIeq (x : E) : ⟪F x, ψ x • ((W x - a x) -
          (W1p.gradient lift (x+H) - W1p.gradient lift x)) +
          (W1p.value (u-lift) (x + H) - W1p.value (u-lift) x) • ∇ ψ x⟫_ℝ = I x := by
      rw [gradient_sq_cutoff hη, inner_add_right, real_inner_smul_right,
        smul_smul, real_inner_smul_right]
      dsimp only [I, ψ, d, ℓ]
      rw [smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul]
      field_simp [ht₀.ne']
    have hTest' : Integrable I ν ∧ (∫ x, I x ∂ν) = 0 := by
      let I₀ := fun x => ⟪F x, ψ x • ((W x - a x) -
          (W1p.gradient lift (x+H) - W1p.gradient lift x)) +
          (W1p.value (u-lift) (x + H) - W1p.value (u-lift) x) • ∇ ψ x⟫_ℝ
      change Integrable I₀ ν ∧ (∫ x, I₀ x ∂ν) = 0 at hTest
      rw [show I₀ = I from funext hIeq] at hTest
      exact hTest
    have hMain := integrable_lifted_naturalGradient_difference_energy_le (v := a) (w := W)
      (J := F) (η := η) (g := ∇ η) (d := d) (b := ℓ) hp hc hC ht₀.le hvar.aestronglyMeasurable
      hW.aestronglyMeasurable hη.continuous.aestronglyMeasurable hgrad.aestronglyMeasurable
      hη01 hB hgB hR hd hℓ hbound hTest'.1 hTest'.2
    have hMain' : c / 2 * (∫ x, ‖Nη x‖ ^ 2 ∂ν) ≤ t^2 * G := by
      have h := hMain.2
      calc
        _ ≤ (A₁ * t^2) *
            ((4 + B^2) * (∫ x, R x ^ p ∂ν) + B^2 * (∫ x, |d x| ^ p ∂ν) + 2 * ∫ x, ‖ℓ x‖ ^ p ∂ν) := h
        _ ≤ (A₁ * t^2) * A₂ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRE (by positivity))
            (mul_le_mul_of_nonneg_left hdE (by positivity))) (mul_le_mul_of_nonneg_left hℓE (by positivity))
        _ = _ := by dsimp [G]; ring
    have hENorm (x : E) (hx : x ∈ U) : ‖Z x‖^2 = (t⁻¹)^2 * ‖Nη x‖^2 := by
      have hηx := hηU x hx
      simp only [Z, Nη, hηx, one_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ht₀.le), mul_pow]
    have hηInt : Integrable (fun x => ‖Nη x‖^2) ν := hMain.1
    have hZi : Integrable (fun x => ‖Z x‖^2) νU :=
      ((hηInt.mono_measure hνUV).const_mul ((t⁻¹)^2)).congr
        (ae_restrict_of_forall_mem U.isOpen.measurableSet fun x hx => (hENorm x hx).symm)
    have hZlim : (∫ x, ‖Z x‖^2 ∂νU) ≤ 2 * G / c := by
      have hI : (∫ x, ‖Nη x‖^2 ∂ν) ≤ t^2 * (2 * G / c) := by
        apply (mul_le_mul_iff_right₀ (show 0 < c / 2 by positivity)).1
        convert hMain' using 1
        field_simp
      calc
        _ = (t⁻¹)^2 * ∫ x, ‖Nη x‖^2 ∂νU := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_restrict_of_forall_mem U.isOpen.measurableSet hENorm)
        _ ≤ (t⁻¹)^2 * ∫ x, ‖Nη x‖^2 ∂ν :=
          mul_le_mul_of_nonneg_left (integral_mono_measure hνUV
            (Eventually.of_forall fun x => sq_nonneg _) hηInt) (sq_nonneg _)
        _ ≤ (t⁻¹)^2 * (t^2 * (2 * G / c)) := mul_le_mul_of_nonneg_left hI (sq_nonneg _)
        _ = _ := by field_simp [ht₀.ne']
    have hZa : AEStronglyMeasurable Z νU :=
      (((hnc.comp_aestronglyMeasurable hW.aestronglyMeasurable).sub hN.aestronglyMeasurable).const_smul
        (t⁻¹)).mono_measure hνUV
    have hZL := (memLp_two_iff_integrable_sq_norm hZa).2 hZi
    have hQnorm := integral_norm_rpow_eq_norm_toLp_rpow (p := (2 : ℝ≥0∞)) (by simp) (by simp) hZL
    have hQnorm' : ‖hZL.toLp Z‖^2 = ∫ x, ‖Z x‖^2 ∂νU := by simpa using hQnorm.symm
    have hRpos : 0 ≤ 2 * G / c := by positivity
    have hQbound : ‖hZL.toLp Z‖ ≤ Real.sqrt (2 * G / c) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [hQnorm', Real.sq_sqrt hRpos]
      exact hZlim
    refine ⟨hZa, ?_⟩
    rw [← ENNReal.ofReal_toReal hZL.eLpNorm_ne_top, ← Lp.norm_toLp Z hZL]
    exact ENNReal.ofReal_le_ofReal hQbound
  have hFreq := hSteps.frequently.filter_mono
    (nhdsWithin_mono (0 : ℝ) (show Ioi 0 ⊆ ({0} : Set ℝ)ᶜ from fun _ hx => hx.ne'))
  obtain ⟨DN, hDN, hDNp⟩ := exists_hasWeakLineDerivOn_memLp_of_vector_difference_quotient_bound
    v e hN₀ (Real.sqrt_nonneg _) hFreq
  exact ⟨DN, hDN, hN₀, hDNp⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakLineDerivOn_naturalGradient_of_local_lifted_weakFlux
