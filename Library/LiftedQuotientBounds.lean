import TangentialNaturalGradient
import TauCeti.Analysis.Sobolev.Translation
import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Gradient ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
private theorem eLpNorm_quotient_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) {K : ℝ≥0∞}
    (h : eLpNorm (fun x => f (x + t • v) - f x) p μ ≤ ‖t • v‖ₑ * K) :
    eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x)) p μ ≤ K := by
  change eLpNorm (t⁻¹ • fun x => f (x + t • v) - f x) p μ ≤ K
  rw [eLpNorm_const_smul]
  calc
    _ ≤ ‖t⁻¹‖ₑ * (‖t • v‖ₑ * K) := by gcongr
    _ = _ := by
      have hh : ‖t • v‖ₑ = ‖t‖ₑ := by
        rw [← ofReal_norm, norm_smul, hv, mul_one, ofReal_norm]
      rw [hh, ← mul_assoc, ← eNorm_mul, inv_mul_cancel₀ ht.ne', eNorm_one, one_mul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integral_rpow_le_of_eLpNorm_le {F : Type*} [NormedAddCommGroup F]
    {f : E → F} {r : ℝ} (hr : 0 < r) {ν : Measure E}
    (hf : MemLp f (ENNReal.ofReal r) ν) {C : ℝ≥0∞} (hC : C ≠ (⊤ : ℝ≥0∞))
    (h : eLpNorm f (ENNReal.ofReal r) ν ≤ C) :
    (∫ x, ‖f x‖ ^ r ∂ν) ≤ C.toReal ^ r := by
  have hh := integral_norm_rpow_eq_norm_toLp_rpow (ENNReal.ofReal_ne_zero_iff.2 hr) ENNReal.ofReal_ne_top hf
  rw [ENNReal.toReal_ofReal hr.le, Lp.norm_toLp] at hh
  rw [hh]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hC h) hr.le

/-- The ordinary p-energy inputs for the lifted tangential difference test
are uniform when the lift has a globally smooth compactly supported representative. -/
theorem exists_uniform_lifted_tangential_quotient_energies
    {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    {v : E} (hv : ‖v‖ = 1)
    (hshift : ∀ t : ℝ, MapsTo (· + t • v) Ω Ω)
    (hback : ∀ (t : ℝ) x, x + t • v ∈ Ω → x ∈ Ω)
    (u lift : W1p μ Ω (ENNReal.ofReal r))
    (hz : u - lift ∈ w1p0Submodule μ Ω (ENNReal.ofReal r))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hg : (W1p.gradient lift : E → E) =ᵐ[μ.restrict (Ω : Set E)] ∇ f) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ t > (0 : ℝ), let ν := μ.restrict (Ω : Set E)
      let d := fun x => t⁻¹ * (W1p.value (u-lift) (x+t•v) - W1p.value (u-lift) x)
      let ℓ := fun x => t⁻¹ • (W1p.gradient lift (x+t•v) - W1p.gradient lift x)
      let R := fun x => ‖W1p.gradient u x‖ + ‖W1p.gradient u (x+t•v)‖
      MemLp d (ENNReal.ofReal r) ν ∧ MemLp ℓ (ENNReal.ofReal r) ν ∧
        (∫ x, |d x| ^ r ∂ν) ≤ Q ∧ (∫ x, ‖ℓ x‖ ^ r ∂ν) ≤ Q ∧
        (∫ x, R x ^ r ∂ν) ≤ Q := by
  let P := ENNReal.ofReal r
  let ν := μ.restrict (Ω : Set E)
  let z : W1p0 μ Ω P := ⟨u - lift, hz⟩
  let zz := (W1p0.extendByZeroL le_top z : W1p μ ⊤ P)
  let G := ∇ f
  have hG : ContDiff ℝ 1 G :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num))
  have hGc : HasCompactSupport G := hfc.fderiv ℝ |>.comp_left (map_zero _)
  have hDG : MemLp (fderiv ℝ G) P μ :=
    (hG.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hGc.fderiv ℝ)
  let Cz := ‖W1p.gradient (u - lift)‖ₑ
  let Cf := eLpNorm (fderiv ℝ G) P μ
  let Cu := 2 * eLpNorm (W1p.gradient u : E → E) P ν
  have hCz : Cz ≠ (⊤ : ℝ≥0∞) := eNorm_ne_top
  have hCf : Cf ≠ (⊤ : ℝ≥0∞) := hDG.eLpNorm_ne_top
  have hCu : Cu ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top (by simp) (Lp.memLp _).eLpNorm_ne_top
  let Q := Cz.toReal ^ r + Cf.toReal ^ r + Cu.toReal ^ r
  refine ⟨Q, by dsimp [Q]; positivity, fun t ht => ?_⟩
  intro ν' d ℓ R
  let H := t • v
  have hpre : (· + H) ⁻¹' (Ω : Set E) = Ω :=
    Subset.antisymm (fun x hx => hback t x hx) fun x hx => hshift t hx
  have hmp : MeasurePreserving (· + H) ν ν := by
    have hs := (measurePreserving_add_right μ H).restrict_preimage Ω.isOpen.measurableSet
    rw [hpre] at hs
    exact hs
  have hzVal : (W1p.value zz : E → ℝ) =ᵐ[ν] W1p.value (u-lift) := by
    rw [show zz = (W1p0.extendByZeroL le_top z : W1p μ ⊤ P) from rfl, W1p0.value_extendByZeroL]
    have hzI : ⇑(extendByZeroLpₗᵢ ℝ μ Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.value (u-lift))) =ᵐ[μ]
        (Ω : Set E).indicator (W1p.value (u-lift) : E → ℝ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.value (u-lift))
    filter_upwards [hzI.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := μ) Ω.isOpen.measurableSet] with x hx hxO
    rw [hx, indicator_of_mem hxO]
  have hd : MemLp d P ν :=
    (((Lp.memLp (W1p.value (u-lift))).comp_add_right_restrict_of_mapsTo (hshift t)).sub
      (Lp.memLp (W1p.value (u-lift)))).const_mul t⁻¹
  have hℓ : MemLp ℓ P ν :=
    (((Lp.memLp (W1p.gradient lift)).comp_add_right_restrict_of_mapsTo (hshift t)).sub
      (Lp.memLp (W1p.gradient lift))).const_smul t⁻¹
  have hu : MemLp (W1p.gradient u : E → E) P ν := Lp.memLp _
  have hu' : MemLp (fun x => W1p.gradient u (x+H)) P ν := hu.comp_add_right_restrict_of_mapsTo (hshift t)
  have hR : MemLp R P ν := hu.norm.add hu'.norm
  have hdEq : (fun x => t⁻¹ • (W1p.value zz (x+H) - W1p.value zz x)) =ᵐ[ν] d := by
    filter_upwards [hzVal, hmp.quasiMeasurePreserving.ae_eq_comp hzVal] with x hx hy
    change W1p.value zz (x+H) = W1p.value (u-lift) (x+H) at hy
    change t⁻¹ * (W1p.value zz (x+H) - W1p.value zz x) = _
    rw [hx, hy]
  have hℓEq : (fun x => t⁻¹ • (G (x+H) - G x)) =ᵐ[ν] ℓ := by
    filter_upwards [hg, hmp.quasiMeasurePreserving.ae_eq_comp hg] with x hx hy
    change W1p.gradient lift (x+H) = G (x+H) at hy
    change _ = t⁻¹ • (W1p.gradient lift (x+H) - W1p.gradient lift x)
    rw [hx, hy]
  have hdN : eLpNorm d P ν ≤ Cz := by
    rw [← eLpNorm_congr_ae hdEq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_quotient_le hv ht (W1p0.eLpNorm_value_extendByZeroL_comp_add_sub_le_mul_enorm_gradient H z))
  have hℓN : eLpNorm ℓ P ν ≤ Cf := by
    rw [← eLpNorm_congr_ae hℓEq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_quotient_le hv ht (hG.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv Fact.out H))
  have hRN : eLpNorm R P ν ≤ Cu := by
    have hh : eLpNorm R P ν ≤
        eLpNorm (fun x => ‖W1p.gradient u x‖) P ν +
          eLpNorm (fun x => ‖W1p.gradient u (x + H)‖) P ν :=
      eLpNorm_add_le (show 1 ≤ P from Fact.out)
    have he : eLpNorm (fun x => ‖W1p.gradient u (x + H)‖) P ν =
        eLpNorm (fun x => ‖W1p.gradient u x‖) P ν :=
      eLpNorm_comp_measurePreserving hu.norm.aestronglyMeasurable hmp
    rw [he, eLpNorm_norm, ← two_mul] at hh <;> try exact hu.aestronglyMeasurable
    exact hh
  refine ⟨hd, hℓ, ?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using (integral_rpow_le_of_eLpNorm_le (by linarith : 0 < r) hd hCz hdN).trans
      (by dsimp only [Q]; linarith [Real.rpow_nonneg (ENNReal.toReal_nonneg (a := Cf)) r, Real.rpow_nonneg (ENNReal.toReal_nonneg (a := Cu)) r] : Cz.toReal ^ r ≤ Q)
  · exact (integral_rpow_le_of_eLpNorm_le (by linarith : 0 < r) hℓ hCf hℓN).trans
      (by dsimp only [Q]; linarith [Real.rpow_nonneg (ENNReal.toReal_nonneg (a := Cz)) r, Real.rpow_nonneg (ENNReal.toReal_nonneg (a := Cu)) r])
  · have hh := (integral_rpow_le_of_eLpNorm_le (by linarith : 0 < r) hR hCu hRN).trans
      (show Cu.toReal ^ r ≤ Q by dsimp only [Q]; linarith [Real.rpow_nonneg (ENNReal.toReal_nonneg (a := Cz)) r, Real.rpow_nonneg (ENNReal.toReal_nonneg (a := Cf)) r])
    simpa only [show ∀ x, ‖R x‖ = R x from fun x => Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hh

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_uniform_lifted_tangential_quotient_energies
