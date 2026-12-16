import ReflectionIntegralTransport
import ReflectionScalarLp
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- Scalar two-scale bounds transferred to the actual full-plane L² norm. -/
theorem twoScaleScalar_canonical_norm_sq_bound
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
    (hpos : Integrable (fun z => f z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (v : Lp ℝ 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
    (hv : v =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      fun x => twoScaleScalar f a b x.ofLp) :
    ‖v‖ ^ 2 ≤ (1 + 2 * a ^ 2 + b ^ 2) *
      ∫ z, f z ^ 2 ∂((volume.restrict (Ioi 0)).prod volume) := by
  obtain ⟨hm, hb⟩ := twoScaleScalar_memLp_bound f hf a b hpos
  rw [fullPlane_norm_sq_product v _ hv]
  have he := MemLp.norm_toLp_sq hm
  simp only [Real.norm_eq_abs, sq_abs] at he
  rw [← he]
  exact hb

/-- A uniform norm bound for any one of the two-scale coordinate components. -/
theorem twoScaleScalar_canonical_norm_bound
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (a b C : ℝ) (hC : 0 ≤ C)
    (hcoef : 1 + 2 * a ^ 2 + b ^ 2 ≤ C ^ 2)
    (v : Lp ℝ 2 ((volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)))
    (w : Lp ℝ 2 ((volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)))
    (hv : v =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      fun x => twoScaleScalar f a b x.ofLp)
    (hw : w =ᵐ[(volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)]
      fun x => f x.ofLp) : ‖v‖ ≤ C * ‖w‖ := by
  have hwmem : MemLp (fun x : ReflectionPlane => f x.ofLp) 2
      ((volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)) :=
    (Lp.memLp w).ae_eq hw
  have hpos := halfSpace_product_integrable_sq _ hwmem
  have hb := twoScaleScalar_canonical_norm_sq_bound f hf a b (by simpa using hpos) v hv
  rw [← halfSpace_norm_sq_product w f hw] at hb
  have hn : 0 ≤ (1 + 2 * a ^ 2 + b ^ 2) := by positivity
  have hw0 := norm_nonneg w
  have hv0 := norm_nonneg v
  have hc : ‖v‖ ^ 2 ≤ (C * ‖w‖) ^ 2 := by
    calc
      ‖v‖ ^ 2 ≤ (1 + 2 * a ^ 2 + b ^ 2) * ‖w‖ ^ 2 := hb
      _ ≤ C ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = (C * ‖w‖) ^ 2 := by ring
  nlinarith [mul_nonneg hC hw0]

#print axioms twoScaleScalar_canonical_norm_bound
#print axioms twoScaleScalar_canonical_norm_sq_bound
end PLaplaceGenus
