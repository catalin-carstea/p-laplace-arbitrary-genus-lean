import MetricSupport.ConformalEnergy
import NormPowerConvexity
import Mathlib.Analysis.InnerProductSpace.Convex

open Set Matrix

namespace PLaplaceGenus

/-- Strict convexity of the coordinate energy density in the differential,
for every smooth elliptic metric at the point and every exponent above one. -/
theorem strictConvexOn_energyDensity {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef) :
    StrictConvexOn ℝ Set.univ (energyDensity p G) := by
  let metricNormed := G⁻¹.toNormedAddCommGroup hG.inv
  let metricInner : @InnerProductSpace ℝ Covector _ metricNormed.toSeminormedAddCommGroup :=
    G⁻¹.toInnerProductSpace hG.inv.posSemidef
  let : NormedAddCommGroup Covector := metricNormed
  let : @InnerProductSpace ℝ Covector _ metricNormed.toSeminormedAddCommGroup := metricInner
  have hnorm (v : Covector) :
      @norm Covector metricNormed.toNorm v = Real.sqrt (lengthSq G v) := by
    rw [@norm_eq_sqrt_real_inner Covector metricNormed.toSeminormedAddCommGroup metricInner]
    change Real.sqrt ((G⁻¹ *ᵥ v) ⬝ᵥ star v) = _
    rw [dotProduct_comm]
    simp [lengthSq]
  have hpow (v : Covector) :
      (@norm Covector metricNormed.toNorm v) ^ p = lengthSq G v ^ (p / 2) := by
    rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_mul]
    · ring_nf
    · by_cases hv : v = 0
      · simp [lengthSq, hv]
      · exact (by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv :
          0 < lengthSq G v).le
  have hstrict : StrictConvexOn ℝ Set.univ
      (fun v : Covector => (@norm Covector metricNormed.toNorm v) ^ p) :=
    @strictConvexOn_norm_rpow Covector metricNormed inferInstance inferInstance p hp
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := hstrict.2 hx hy hxy ha hb hab
  simp only [hpow, smul_eq_mul] at h
  have hscaled := mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 hG.det_pos)
  simpa only [energyDensity, smul_eq_mul, mul_add, mul_left_comm (Real.sqrt G.det)] using hscaled

end PLaplaceGenus
