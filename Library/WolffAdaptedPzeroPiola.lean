import CoordinatePiola
import WolffAdaptedMetricFlux
import WolffTestedPhysicalEquation

noncomputable section

open Function Filter Set Matrix TopologicalSpace
open scoped ContDiff Topology Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The adapted background flux is the Piola transform of the developed
background flux. The exponential on the right retains the developed x/h. -/
theorem wolffAdaptedBackgroundFlux_piola_pointwise
    {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    (γ : E → ℝ) (P : E → Mat₂) (a : E → E) (x X z : E)
    (hP : 0 < (P X).det)
    (ha : a X = Real.exp ((x 0 - X 0) / h) • z) :
    WithLp.ofLp (wolffAdaptedBackgroundFlux p h γ P a X) =
      (P X).det⁻¹ • ((P X) *ᵥ WithLp.ofLp
        (physicalWolffFluxWeight p h x • (γ X • radialPFlux p z))) := by
  have hscale : (h⁻¹ * Real.exp (X 0 / h)) * Real.exp ((x 0 - X 0) / h) =
      h⁻¹ * Real.exp (x 0 / h) := by
    rw [mul_assoc, ← Real.exp_add, ← add_div]
    congr 2
    ring
  unfold wolffAdaptedBackgroundFlux wolffMetricFluxAt
  rw [WithLp.ofLp_toLp, ha, smul_smul, hscale, fluxVector_adapted_eq_piola_radial hp hP,
    radialPFlux_positive_smul p (mul_pos (inv_pos.mpr hh) (Real.exp_pos _)),
    rpow_exp_over_wavelength p h hh x]
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_smul]
  congr 1
  ring

/-- Convert the exact developed divergence of the background into the
normalized physical residual in the true adapted chart. -/
theorem wolffAdaptedBackgroundFlux_normalized_piola
    {p h κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (Φ : E → E) (γ γ' : E → ℝ) (P : E → Mat₂) (a Z : E → E) (J : E → E)
    (x : E) (hΦ : ContDiffAt ℝ 2 Φ x)
    (hP : ∀ᶠ y in 𝓝 x, P (Φ y) = euclideanJacobian (fderiv ℝ Φ y))
    (hdet : ∀ᶠ y in 𝓝 x, 0 < (P (Φ y)).det)
    (hγ : ∀ᶠ y in 𝓝 x, γ' (Φ y) = γ y)
    (hγpos : 0 < γ x)
    (ha : ∀ᶠ y in 𝓝 x, a (Φ y) = Real.exp ((y 0 - Φ y 0) / h) • Z y)
    (hJ : ∀ᶠ y in 𝓝 x, J (Z y) = radialPFlux p (Z y))
    (hW : DifferentiableAt ℝ (wolffAdaptedBackgroundFlux p h γ' P a) (Φ x))
    (R : ℝ)
    (hR : coordinateDivergence (fun y => physicalWolffFluxWeight p h y • (γ y • J (Z y))) x =
      γ x * h ^ (-p) * Real.exp ((p-1)*x 0/h) * R) :
    wolffAdaptedNormalization p h κ γ' (Φ x) *
      coordinateDivergence (wolffAdaptedBackgroundFlux p h γ' P a) (Φ x) =
      Real.exp ((p-1)*(x 0 - Φ x 0)/h) / (κ * (P (Φ x)).det) * R := by
  let V := fun y => physicalWolffFluxWeight p h y • (γ y • J (Z y))
  let W := wolffAdaptedBackgroundFlux p h γ' P a
  have hPiola : ∀ᶠ y in 𝓝 x, WithLp.ofLp (W (Φ y)) =
      (euclideanJacobian (fderiv ℝ Φ y)).det⁻¹ •
        (euclideanJacobian (fderiv ℝ Φ y) *ᵥ WithLp.ofLp (V y)) := by
    filter_upwards [hP, hdet, hγ, ha, hJ] with y hp' hd' hg' ha' hJ'
    rw [show W = wolffAdaptedBackgroundFlux p h γ' P a from rfl,
      wolffAdaptedBackgroundFlux_piola_pointwise hp hh γ' P a y (Φ y) (Z y) hd' ha',
      ← hp']
    simp only [V, hg', hJ']
  have hdiv := coordinateDivergence_piola hΦ hW
    (hP.self_of_nhds ▸ hdet.self_of_nhds) hPiola
  rw [← hP.self_of_nhds] at hdiv
  rw [show coordinateDivergence (wolffAdaptedBackgroundFlux p h γ' P a) (Φ x) =
    (P (Φ x)).det⁻¹ * coordinateDivergence V x from hdiv]
  rw [show coordinateDivergence V x = _ from hR]
  unfold wolffAdaptedNormalization
  rw [hγ.self_of_nhds, Real.rpow_neg hh.le]
  rw [show (p-1)*(x 0 - Φ x 0)/h =
    -((p-1)*Φ x 0/h) + (p-1)*x 0/h by ring, Real.exp_add]
  field_simp [hκ.ne', hγpos.ne', hdet.self_of_nhds.ne', (Real.rpow_pos_of_pos hh p).ne']

#print axioms wolffAdaptedBackgroundFlux_piola_pointwise
#print axioms wolffAdaptedBackgroundFlux_normalized_piola
end PLaplaceGenus.Wolff
