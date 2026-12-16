import WolffAdaptedConformalMetric
import SurfacePiola
import WolffDevelopedGradientRead

noncomputable section

open Filter Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

/-- The strong equation of the adapted effective-weight flux is the
original weighted equation after the reference-coordinate change. -/
theorem coordinateDivergence_conformal_adapted_zero
    {p : ℝ} (hp : 1 < p) {O : Opens E}
    (φ : E → E) (hφ : ContDiffOn ℝ 2 φ O)
    (u v : E → ℝ) (hu : EqOn u (v ∘ φ) O)
    (hv : ∀ x ∈ O, DifferentiableAt ℝ v (φ x))
    (P₀ Q G : E → Mat₂) (σ γ logFactor : E → ℝ)
    (hP : ∀ x ∈ O, (P₀ x).det ≠ 0)
    (hQ : ∀ x ∈ O, (Q (φ x)).det ≠ 0)
    (hPos : ∀ x ∈ O, (G x).PosDef)
    (hJ : ∀ x ∈ O, let P := euclideanJacobian (fderiv ℝ φ x)
      0 < P.det ∧ P = Q (φ x) * P₀ x)
    (hG : ∀ x ∈ O, G x = Real.exp (2 * logFactor x) • ((P₀ x)ᵀ * P₀ x))
    (hγ : ∀ x ∈ O, γ (φ x) = σ x * Real.exp ((2-p) * logFactor x)) :
    let V (x : E) := WithLp.toLp 2 (σ x • fluxVector p (G x) (WithLp.ofLp (gradient u x)))
    let W (y : E) := WithLp.toLp 2 (γ y • fluxVector p ((Q y)⁻¹ᵀ * (Q y)⁻¹)
      (WithLp.ofLp (gradient v y)))
    (∀ x ∈ O, DifferentiableAt ℝ W (φ x)) →
    (∀ x ∈ O, coordinateDivergence W (φ x) = 0) →
    ∀ x ∈ O, coordinateDivergence V x = 0 := by
  intro V W hW hWeak x hx
  have hMetric (y : E) (hy : y ∈ O) :
      let P := euclideanJacobian (fderiv ℝ φ y)
      P⁻¹ᵀ * G y * P⁻¹ = Real.exp (2 * logFactor y) • ((Q (φ y))⁻¹ᵀ * (Q (φ y))⁻¹) := by
    dsimp only
    rw [(hJ y hy).2]
    exact inverseGram_adapted_conformal (hP y hy) (hG y hy)
  have hGrad (y : E) (hy : y ∈ O) :
      WithLp.ofLp (gradient v (φ y)) =
        (euclideanJacobian (fderiv ℝ φ y))⁻¹ᵀ *ᵥ WithLp.ofLp (gradient u y) := by
    have hLocal : u =ᶠ[𝓝 y] (v ∘ φ) := hu.eventuallyEq_of_mem (O.isOpen.mem_nhds hy)
    have hφy := ((hφ y hy).contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by decide)
    exact developedGradient_eq_inverseTranspose_of_eventuallyEq hLocal (hv y hy).hasGradientAt
      hφy _ rfl (isUnit_iff_ne_zero.mpr (hJ y hy).1.ne')
  have hDensity : ∀ᶠ y in 𝓝 x, WithLp.ofLp (W (φ y)) =
      (euclideanJacobian (fderiv ℝ φ y)).det⁻¹ •
        (euclideanJacobian (fderiv ℝ φ y) *ᵥ WithLp.ofLp (V y)) := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    let P := euclideanJacobian (fderiv ℝ φ y)
    let A := (Q (φ y))⁻¹ᵀ * (Q (φ y))⁻¹
    let a := WithLp.ofLp (gradient u y)
    let b := WithLp.ofLp (gradient v (φ y))
    change γ (φ y) • fluxVector p A b = P.det⁻¹ • (P *ᵥ (σ y • fluxVector p (G y) a))
    have hGradRead : b = P⁻¹ᵀ *ᵥ a := hGrad y hy
    have hMetricRead : P⁻¹ᵀ * G y * P⁻¹ = Real.exp (2 * logFactor y) • A := hMetric y hy
    rw [hγ y hy, ← fluxVector_exp_conformal (adaptedChartMetric_posDef (hQ y hy)) b,
      ← hMetricRead, hGradRead, fluxVector_change_coordinates hp (hPos y hy) (hJ y hy).1,
      Matrix.mulVec_smul, smul_comm (σ y) P.det⁻¹]
  have hφAt : ContDiffAt ℝ 2 φ x := (hφ x hx).contDiffAt (O.isOpen.mem_nhds hx)
  have hEq := coordinateDivergence_piola hφAt (hW x hx) (hJ x hx).1 hDensity
  rw [hWeak x hx] at hEq
  exact (mul_eq_zero.mp hEq.symm).resolve_left (inv_ne_zero (hJ x hx).1.ne')

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.coordinateDivergence_conformal_adapted_zero
