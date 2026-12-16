import WolffDevelopingRemainderRead
import WolffNormalizedGraphZero

noncomputable section
set_option maxHeartbeats 1600000

open Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Select one graph-valued physical nonlinear remainder from the
difference estimates. The physical flux difference law supplies the
Lipschitz inequality for differences of this one map. -/
theorem exists_developingAtlas_remainderMap
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω)
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    (p h : ℝ) (a : M → E) (c P G : (Fin 2 × Fin 2) → M → ℝ) (q : M → ℝ)
    {ε K : ℝ} (hε : 0 ≤ ε)
    (hPair : ∀ r s : ChartSobolevGraph Ω 4 J,
      normalizedSurfaceGraphNorm h r ≤ ε → normalizedSurfaceGraphNorm h s ≤ ε →
      ∃ v : ChartSobolevGraph Ω 2 J, DevelopingRemainderRead A p h a c P G q r s v ∧
        normalizedSurfaceGraphNorm h v ≤ K *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s)) :
    ∃ N : ChartSobolevGraph Ω 4 J → ChartSobolevGraph Ω 2 J, N 0 = 0 ∧
      (∀ r, normalizedSurfaceGraphNorm h r ≤ ε → DevelopingRemainderRead A p h a c P G q r 0 (N r)) ∧
      ∀ r s, normalizedSurfaceGraphNorm h r ≤ ε → normalizedSurfaceGraphNorm h s ≤ ε →
        normalizedSurfaceGraphNorm h (N r - N s) ≤ K *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s) := by
  classical
  have h₀ : normalizedSurfaceGraphNorm h (0 : ChartSobolevGraph Ω 4 J) ≤ ε :=
    (normalizedSurfaceGraphNorm_zero (Ω := Ω) (J := J) h 4).le.trans hε
  let N (r : ChartSobolevGraph Ω 4 J) : ChartSobolevGraph Ω 2 J :=
    if hr : normalizedSurfaceGraphNorm h r ≤ ε then (hPair r 0 hr h₀).choose else 0
  have hN (r : ChartSobolevGraph Ω 4 J) (hr : normalizedSurfaceGraphNorm h r ≤ ε) :
      DevelopingRemainderRead A p h a c P G q r 0 (N r) := by
    have he : N r = (hPair r 0 hr h₀).choose := dite_eq_left hr
    exact Eq.mpr (congrArg (DevelopingRemainderRead A p h a c P G q r 0) he)
      (hPair r 0 hr h₀).choose_spec.1
  refine ⟨N, ?_, hN, ?_⟩
  · have hZ := (hN 0 h₀).sub (hN 0 h₀)
    have hZ' := Eq.mp (congrArg (DevelopingRemainderRead A p h a c P G q 0 0) (sub_self (N 0))) hZ
    exact (hN 0 h₀).unique hJ hZ'
  · intro r s hr hs
    have hspec := (hPair r s hr hs).choose_spec
    have he := ((hN r hr).sub (hN s hs)).unique hJ hspec.1
    exact (congrArg (normalizedSurfaceGraphNorm h) he).le.trans hspec.2

#print axioms exists_developingAtlas_remainderMap
end PLaplaceGenus.Wolff
