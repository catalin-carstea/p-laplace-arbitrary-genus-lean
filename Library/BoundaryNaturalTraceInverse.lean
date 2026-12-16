import BoundaryNaturalTraceGraphParameter
import NaturalGradientInverseLp

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)

/-- A point on the natural trace graph has exactly the prescribed
tangential coordinate after inversion of the radial power. -/
theorem inverseNaturalPower_snd_of_naturalTraceGraph
    {p : ℝ} (hp : 2 ≤ p) (b n : ℝ) :
    let hs : 0 ≤ (p - 2) / 2 := by linarith
    (inverseNaturalPower p (WithLp.toLp 2 (n, naturalTraceGraph hs b n) : F)).snd = b := by
  intro hs
  let s := (p - 2) / 2
  obtain ⟨a, ha⟩ := naturalTraceNormal_surjective hs b n
  let v : F := WithLp.toLp 2 (a, b)
  have hv : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]
  have hNorm : ‖v‖ ^ s = (a ^ 2 + b ^ 2) ^ (s / 2) := by
    rw [← hv, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hN : radialGradientPower s v = WithLp.toLp 2 (n, naturalTraceGraph hs b n) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ‖v‖ ^ s * a = n
      rw [hNorm, mul_comm]
      exact ha
    · change ‖v‖ ^ s * b = naturalTraceGraph hs b n
      rw [← ha, naturalTraceGraph_read, hNorm, naturalTraceTangent, mul_comm]
  rw [← hN]
  change (radialGradientPower ((s + 1)⁻¹ - 1) (radialGradientPower s v)).snd = b
  rw [radialGradientPower_inverse (show -1 < s by change 0 ≤ s at hs; linarith)]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.inverseNaturalPower_snd_of_naturalTraceGraph
