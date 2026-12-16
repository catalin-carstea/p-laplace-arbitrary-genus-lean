import Proof.WolffFluxRemainder
import Proof.WolffCellCoefficients
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differential of the normalized radial flux at a nonzero covector. -/
theorem hasFDerivAt_radialPFlux_ne_zero (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialPFlux p)
      (‖x‖ ^ (p - 2) • ContinuousLinearMap.id ℝ E +
        (((p - 2) * ‖x‖ ^ ((p - 2) - 2)) • innerSL ℝ x).smulRight x) x := by
  let a := p - 2
  change HasFDerivAt (fun z : E => ‖z‖ ^ a • z)
    (‖x‖ ^ a • ContinuousLinearMap.id ℝ E + ((a * ‖x‖ ^ (a - 2)) • innerSL ℝ x).smulRight x) x
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hSq := hasFDerivAt_norm_rpow x (by norm_num : (1 : ℝ) < 2)
  have hPow := hSq.rpow_const (p := a / 2)
    (Or.inl ((Real.rpow_ne_zero hn.le (by norm_num : (2 : ℝ) ≠ 0)).2 hn.ne'))
  have hident : (fun w : E => (‖w‖ ^ (2 : ℝ)) ^ (a / 2)) = fun w => ‖w‖ ^ a := by
    ext w
    rw [← Real.rpow_mul (norm_nonneg w), show (2 : ℝ) * (a / 2) = a by ring]
  rw [hident] at hPow
  have hCoeff : (a / 2) * (‖x‖ ^ (2 : ℝ)) ^ (a / 2 - 1) * (2 * ‖x‖ ^ ((2 : ℝ) - 2)) =
      a * ‖x‖ ^ (a - 2) := by
    rw [← Real.rpow_mul (norm_nonneg x), show (2 : ℝ) * (a / 2 - 1) = a - 2 by ring]
    norm_num
    ring
  rw [smul_smul, hCoeff] at hPow
  exact hPow.smul (hasFDerivAt_id x)

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The actual two fast components of the unmodulated Wolff profile. -/
noncomputable def fastProfileVector {p : ℝ} (hp : 1 < p) (s : ℝ) : P :=
  WithLp.toLp 2 ![profile hp s, velocity hp s]

theorem norm_fastProfileVector {p : ℝ} (hp : 1 < p) (s : ℝ) :
    ‖fastProfileVector hp s‖ = amplitude hp s := by
  have hsq : ‖fastProfileVector hp s‖ ^ 2 = amplitude hp s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖profile hp s‖ ^ 2 + ‖velocity hp s‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs, profile, velocity]
    nlinarith [Real.sin_sq_add_cos_sq (phase hp s)]
  exact (sq_eq_sq₀ (norm_nonneg _) (amplitude_pos hp s).le).mp hsq

/-- The derivative scales with degree p−2 under positive radial dilation. -/
theorem fderiv_radialPFlux_smul (p : ℝ) {a : ℝ} (ha : 0 < a) {x : E}
    (hx : x ≠ 0) (w : E) :
    fderiv ℝ (radialPFlux p) (a • x) w =
      a ^ (p - 2) • fderiv ℝ (radialPFlux p) x w := by
  let A : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have he : radialPFlux p ∘ A = a ^ (p - 1) • radialPFlux p := by
    funext z
    change ‖a • z‖ ^ (p - 2) • (a • z) = a ^ (p - 1) • (‖z‖ ^ (p - 2) • z)
    rw [norm_smul, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg z),
      smul_smul, smul_smul, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
    congr 1
    ring
  have hax : a • x ≠ 0 := smul_ne_zero ha.ne' hx
  have hJ₁ : DifferentiableAt ℝ (radialPFlux p) (A x) :=
    (hasFDerivAt_radialPFlux_ne_zero p hax).differentiableAt
  have hJ : DifferentiableAt ℝ (radialPFlux p) x :=
    (hasFDerivAt_radialPFlux_ne_zero p hx).differentiableAt
  have hchain := (hJ₁.hasFDerivAt.comp x A.hasFDerivAt).fderiv
  rw [he, (hJ.hasFDerivAt.const_smul (a ^ (p - 1))).fderiv] at hchain
  have h := DFunLike.congr_fun hchain (a⁻¹ • w)
  change a ^ (p - 1) • fderiv ℝ (radialPFlux p) x (a⁻¹ • w) =
    fderiv ℝ (radialPFlux p) (a • x) (a • (a⁻¹ • w)) at h
  rw [smul_smul a a⁻¹, mul_inv_cancel₀ ha.ne', one_smul, map_smul, smul_smul,
    ← Real.rpow_neg_one, ← Real.rpow_add ha, show p - 1 + -1 = p - 2 by ring] at h
  exact h.symm


/-- The cell matrix entries are the two components of the radial flux
differential at the fast profile. -/
theorem fderiv_radialPFlux_fastProfileVector {p : ℝ} (hp : 1 < p) (s : ℝ) (w : P) :
    let v := fderiv ℝ (radialPFlux p) (fastProfileVector hp s) w
    v 0 = B11 hp s * w 0 + B12 hp s * w 1 ∧
      v 1 = B12 hp s * w 0 + B22 hp s * w 1 := by
  let z := fastProfileVector hp s
  let ρ := amplitude hp s
  let c := Real.cos (phase hp s)
  let t := Real.sin (phase hp s)
  have hρ : 0 < ρ := amplitude_pos hp s
  have hz : ‖z‖ = ρ := norm_fastProfileVector hp s
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hρ)
  have hExp : ρ ^ ((p - 2) - 2) * ρ ^ (2 : ℕ) = ρ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ]
    congr 1
    push_cast
    ring
  have hin : ⟪z,w⟫_ℝ = ρ * (c * w 0 + t * w 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
    change (ρ * c) * w 0 + (ρ * t) * w 1 = _
    ring
  change (fderiv ℝ (radialPFlux p) z w) 0 = _ ∧ (fderiv ℝ (radialPFlux p) z w) 1 = _
  rw [(hasFDerivAt_radialPFlux_ne_zero p hz₀).fderiv, hz]
  have hApply (i : Fin 2) :
      ((ρ ^ (p - 2) • ContinuousLinearMap.id ℝ P +
        (((p - 2) * ρ ^ ((p - 2) - 2)) • innerSL ℝ z).smulRight z) w) i =
        ρ ^ (p - 2) * w i + (((p - 2) * ρ ^ ((p - 2) - 2)) * ⟪z,w⟫_ℝ) * z i := rfl
  rw [hApply, hApply, hin]
  have h0 : z 0 = ρ * c := rfl
  have h1 : z 1 = ρ * t := rfl
  rw [h0, h1]
  simp only [B11, B12, B22, denom]
  change _ = ρ ^ (p - 2) * (1 + (p - 2) * c ^ 2) * w 0 +
    ρ ^ (p - 2) * ((p - 2) * c * t) * w 1 ∧
    _ = ρ ^ (p - 2) * ((p - 2) * c * t) * w 0 +
      ρ ^ (p - 2) * (c ^ 2 + (p - 1) * t ^ 2) * w 1
  have hdenom : c ^ 2 + (p - 1) * t ^ 2 = 1 + (p - 2) * t ^ 2 := by
    dsimp only [c, t]
    nlinarith [Real.sin_sq_add_cos_sq (phase hp s)]
  rw [hdenom, ← hExp]
  constructor <;> ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasFDerivAt_radialPFlux_ne_zero
#print axioms PLaplaceGenus.Wolff.fderiv_radialPFlux_smul
#print axioms PLaplaceGenus.Wolff.norm_fastProfileVector
#print axioms PLaplaceGenus.Wolff.fderiv_radialPFlux_fastProfileVector
