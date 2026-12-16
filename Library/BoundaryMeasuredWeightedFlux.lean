import BoundaryMeasuredPiola
import SurfaceChartFluxProduct

noncomputable section

open Matrix Set TauCeti
open scoped Matrix InnerProductSpace Manifold

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual coordinate Piola current pairs positively with a
nonzero covector in a positive-definite metric with positive weight. -/
theorem weighted_fluxVector_inner_pos
    {G : Mat₂} (hG : G.PosDef) {weight : ℝ} (hWeight : 0 < weight)
    (p : ℝ) {v : E} (hv : v ≠ 0) :
    0 < ⟪v, (WithLp.toLp 2 (weight • fluxVector p G (WithLp.ofLp v)) : E)⟫_ℝ := by
  have hv' : WithLp.ofLp v ≠ 0 := fun hz => hv (WithLp.ofLp_injective 2 hz)
  have hQ := hG.inv.dotProduct_mulVec_pos hv'
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change 0 < WithLp.ofLp v ⬝ᵥ (weight • fluxVector p G (WithLp.ofLp v))
  rw [dotProduct_smul, smul_eq_mul, fluxVector, dotProduct_smul, smul_eq_mul]
  exact mul_pos hWeight (mul_pos
    (mul_pos (Real.sqrt_pos.2 hG.det_pos) (Real.rpow_pos_of_pos hQ _)) hQ)

/-- Pointwise winding admissibility for the measured current and
derivative, when their flat-face readings are taken from the same
actual weighted flux and covector. -/
theorem boundaryMeasured_piola_sign_of_weightedFlux
    {G P : Mat₂} (hG : G.PosDef) {weight : ℝ} (hWeight : 0 < weight)
    (hP : 0 < P.det) (p : ℝ) (b : OrthonormalBasis (Fin 2) ℝ E)
    {ℓ speed ω : ℝ} (hℓ : 0 < ℓ) (hSpeed : 0 < speed) (hω : 0 < ω)
    (hn : WithLp.ofLp (b 0) = ![-P 1 1 / ℓ, P 0 1 / ℓ])
    (ht : WithLp.ofLp (b 1) = ![-P 0 1 / ℓ, -P 1 1 / ℓ])
    {v : E} (hv : v ≠ 0) {j d : ℝ}
    (hj : j = -speed * (weight * fluxVector p G (WithLp.ofLp v) 0) / ω)
    (hd : d = -speed * v 1 / ω) :
    let v' : E := WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v)
    0 < d * ⟪b 1, v'⟫_ℝ ∨ 0 < j * ⟪b 0, v'⟫_ℝ := by
  let J : E := WithLp.toLp 2 (weight • fluxVector p G (WithLp.ofLp v))
  have hj' : j = -speed * J 0 / ω := hj
  have hs : 0 < speed * ℓ / ω := div_pos (mul_pos hSpeed hℓ) hω
  have hReads := boundaryMeasured_piola_frame_read hP b hℓ hn ht v J (speed := speed) (ω := ω)
  exact boundaryMeasured_piola_homotopy_sign hP b
    (weighted_fluxVector_inner_pos hG hWeight p hv) hs
    (hj'.trans hReads.1) (hd.trans hReads.2)

end PLaplaceGenus

#print axioms PLaplaceGenus.weighted_fluxVector_inner_pos
#print axioms PLaplaceGenus.boundaryMeasured_piola_sign_of_weightedFlux
