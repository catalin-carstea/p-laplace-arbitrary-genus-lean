import WolffFiniteDirectionalJet
import WolffFiniteLinearSchauderGain

noncomputable section

open Function Set MeasureTheory TopologicalSpace TauCeti TauCeti.PDE Metric
open scoped ContDiff Distributions Gradient NNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The finite family consists of all ordered basis words of the given
length and reads the actual derivatives of the single scalar. -/
def basisWordDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (i : Fin k → Fin 2) (u : E → F) : E → F :=
  directionalWordRead ((List.ofFn i).map b) u

/-- The arbitrary finite-order regularity gain once the nonlinear chain
rule has been written as a common linear principal part and smooth
structured sources. The higher-order principal/source split is the
only nonlinear input; the Hölder and C² steps act on the exact tested
derivatives of the original flux. -/
theorem contDiffOn_finite_gain_of_basisWord_fluxSplit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (k : ℕ) {W : Opens E} {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z (4 * r) ⊆ W)
    {u : E → ℝ} (hu : ContDiffOn ℝ (k + 1 : ℕ) u W)
    {J : E → E} (hJ : ContDiffOn ℝ (k : ℕ∞ω) J W)
    (hWeak : ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0)
    {A : E → E →L[ℝ] E} {lo hi : ℝ}
    (hEll : UniformlyEllipticOn (closedBall z (4 * r)) (linearDivergenceMatrix ∘ A) lo hi)
    (hA : ContDiffOn ℝ 2 A W) {a : E → X} (ha : ContDiffOn ℝ 2 a W)
    (Ψ : (Fin k → Fin 2) → X × ((Fin k → Fin 2) → ℝ) → E)
    {S : Set (X × ((Fin k → Fin 2) → ℝ))} (hS : IsOpen S)
    (hΨ : ∀ i, ContDiffOn ℝ 2 (Ψ i) S)
    (hMaps : MapsTo (fun x => (a x, fun i => basisWordDerivative i u x)) W S)
    (hSplit : ∀ i : Fin k → Fin 2, ∀ x ∈ W, basisWordDerivative i J x =
      A x (∇ (basisWordDerivative i u) x) - Ψ i (a x, fun j => basisWordDerivative j u x)) :
    ContDiffOn ℝ (k + 2 : ℕ) u (ball z (r / 8)) := by
  let v (i : Fin k → Fin 2) := basisWordDerivative i u
  have hv (i : Fin k → Fin 2) : ContDiffOn ℝ 1 (v i) W := by
    exact contDiffOn_directionalWordRead ((List.ofFn i).map b) 1 (by simpa using hu)
  have hTest (i : Fin k → Fin 2) (φ : 𝓓(W, ℝ)) : ∫ x in (W : Set E),
      fderiv ℝ (φ : E → ℝ) x (A x (∇ (v i) x) - Ψ i (a x, fun j => v j x)) = 0 := by
    have hRead := directionalWordRead_flux_tests_eq_zero ((List.ofFn i).map b) J
      (by simpa using hJ) hWeak φ
    refine (integral_congr_ae ?_).trans hRead
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) W.isOpen.measurableSet] with x hx
    exact congrArg (fderiv ℝ (φ : E → ℝ) x) (hSplit i x hx).symm
  let V : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
  have hVW : V ≤ W := ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hBall)
  have hC (i : Fin k → Fin 2) : ContDiffOn ℝ 2 (v i) V :=
    contDiffOn_two_family_of_linearDivergence_structuredSources hr hBall
      (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) hEll hA ha v hv Ψ hS hΨ hMaps hTest i
  apply contDiffOn_add_of_directionalWordReads k 2 (hu.mono hVW)
  intro l hl
  subst k
  simpa only [v, basisWordDerivative, List.ofFn_get, Nat.cast_ofNat] using hC l.get

#print axioms contDiffOn_finite_gain_of_basisWord_fluxSplit
end PLaplaceGenus.Wolff
