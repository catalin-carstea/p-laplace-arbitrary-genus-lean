import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology Set

namespace PLaplaceGenus

theorem integrable_norm_rpow_neg_gauss {s : ℝ} (hs : s < 2) :
    Integrable (fun ζ : ℂ => ‖ζ‖ ^ (-s) * Real.exp (-‖ζ‖ ^ 2)) (volume : Measure ℂ) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y : ℝ => y ^ (-s) * Real.exp (-y ^ 2))).2
  apply h
  have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 1 - s) (by linarith)
  refine h2.congr_fun ?_ measurableSet_Ioi
  intro y hy
  have hy' : (0 : ℝ) < y := hy
  simp only [Complex.finrank_real_complex, smul_eq_mul]
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← mul_assoc, show 1 - s = 1 + -s by ring,
    Real.rpow_add hy', Real.rpow_one, neg_one_mul]

theorem gaussian_average_decay {s K : ℝ} (hs : s < 2) (I : ℂ → ℂ)
    (hI : Measurable I) (hK : ∀ k : ℂ, k ≠ 0 → ‖k‖ ^ s * ‖I k‖ ≤ K)
    (hK' : ∀ k : ℂ, ‖I k‖ ≤ K)
    (hlim : Tendsto (fun k : ℂ => ‖k‖ ^ s * ‖I k‖) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun lam : ℝ => lam ^ s •
        ∫ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • I (lam • ζ))
      atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' 0)
  have hpi : 0 < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
  -- rewrite as the integral of a family
  have hrw : ∀ lam : ℝ, lam ^ s • ∫ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • I (lam • ζ)
      = ∫ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • (lam ^ s • I (lam • ζ)) := by
    intro lam
    rw [← integral_smul]
    congr 1
    ext ζ
    rw [smul_comm]
  simp_rw [hrw]
  have := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℂ)) (l := (atTop : Filter ℝ))
    (F := fun (lam : ℝ) (ζ : ℂ) => (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • (lam ^ s • I (lam • ζ)))
    (f := fun _ => (0 : ℂ))
    (bound := fun ζ : ℂ => K * Real.pi⁻¹ * (‖ζ‖ ^ (-s) * Real.exp (-‖ζ‖ ^ 2))) ?_ ?_ ?_ ?_
  · simpa using this
  · refine Eventually.of_forall fun lam => ?_
    have : Measurable (fun ζ : ℂ => (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) •
        (lam ^ s • I (lam • ζ))) := by
      have h1 : Measurable (fun ζ : ℂ => I (lam • ζ)) :=
        hI.comp (measurable_const_smul lam)
      fun_prop
    exact this.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    filter_upwards [(Set.countable_singleton (0 : ℂ)).ae_notMem (volume : Measure ℂ)] with ζ hζ
    have hζ0 : ζ ≠ 0 := by simpa using hζ
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have h1 := hK (lam • ζ) (by simp [hlam.ne', hζ0])
    rw [norm_smul, norm_smul, Real.norm_of_nonneg
      (by positivity : 0 ≤ Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)), Real.norm_of_nonneg
      (Real.rpow_nonneg hlam.le s)]
    rw [norm_smul, Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le hn.le] at h1
    have h2 : lam ^ s = ‖ζ‖ ^ (-s) * (lam ^ s * ‖ζ‖ ^ s) := by
      rw [Real.rpow_neg hn.le]; field_simp
    have h3 : lam ^ s * ‖I (lam • ζ)‖ ≤ ‖ζ‖ ^ (-s) * K := by
      calc lam ^ s * ‖I (lam • ζ)‖ = ‖ζ‖ ^ (-s) * (lam ^ s * ‖ζ‖ ^ s * ‖I (lam • ζ)‖) := by
            rw [Real.rpow_neg hn.le]; field_simp
        _ ≤ ‖ζ‖ ^ (-s) * K := by gcongr
    calc Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2) * (lam ^ s * ‖I (lam • ζ)‖)
        ≤ Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2) * (‖ζ‖ ^ (-s) * K) := by gcongr
      _ = _ := by ring
  · exact ((integrable_norm_rpow_neg_gauss hs).const_mul (K * Real.pi⁻¹))
  · filter_upwards [(Set.countable_singleton (0 : ℂ)).ae_notMem (volume : Measure ℂ)] with ζ hζ
    have hζ0 : ζ ≠ 0 := by simpa using hζ
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : Tendsto (fun lam : ℝ => lam • ζ) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp_rw [norm_smul, Real.norm_eq_abs]
      exact tendsto_abs_atTop_atTop.comp (tendsto_id) |>.atTop_mul_const hn
    have h1 := (hlim.comp hc).const_mul (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2) * ‖ζ‖ ^ (-s))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    simp only [Function.comp, norm_smul, Real.norm_of_nonneg hlam.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)),
      Real.norm_of_nonneg (Real.rpow_nonneg hlam.le s), Real.mul_rpow hlam.le hn.le]
    rw [Real.rpow_neg hn.le]
    field_simp

#print axioms gaussian_average_decay

end PLaplaceGenus
