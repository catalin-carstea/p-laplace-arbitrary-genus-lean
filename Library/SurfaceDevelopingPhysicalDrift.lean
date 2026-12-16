import SurfaceDevelopingTestSpace
import Proof.WolffPhysicalAdjointCoefficients

noncomputable section

open Set Function Matrix
open scoped ContDiff Manifold BigOperators Matrix

namespace PLaplaceGenus

open Wolff RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (κ : M → ChartPlane)

local notation "D" => surfaceDevelopingDualDerivative κ
local notation "Smooth" => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞

/-- The physical drift read directly from the developing coframe. -/
def surfaceDevelopingPhysicalDrift (p h : ℝ) (B : Fin 2 → Fin 2 → M → ℝ)
    (ℓ : Fin 2 → M → ℝ) (j : Fin 2) : M → ℝ :=
  (p / h) • B 0 j + ∑ i, (D i (B i j) + ℓ i * B i j)

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The physical drift along the developing frame reads the finite
coefficient formula before taking the adjoint. -/
theorem surfaceDevelopingPhysicalDrift_eq (p h : ℝ) (B : Fin 2 → Fin 2 → M → ℝ)
    (ℓ : Fin 2 → M → ℝ) (j : Fin 2) (x : M) :
    surfaceDevelopingPhysicalDrift κ p h B ℓ j x =
      correctionPhysicalDrift p h (fun i k => B i k x)
        (fun l i k => D l (B i k) x) (fun i => ℓ i x) j := by
  let A : Mat₂ := fun i k => B i k x
  have he : (A - 1) 0 j = B 0 j x - (if 0 = j then 1 else 0) := by
    rw [Matrix.sub_apply, Matrix.one_apply]
  simp only [surfaceDevelopingPhysicalDrift, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.mul_apply, correctionPhysicalDrift, correctionColumnDivergence]
  change _ = (if j = 0 then p / h else 0) + (p / h) * (A - 1) 0 j + _
  rw [he]
  by_cases hj : j = 0
  · subst j
    simp only [ite_true]
    ring
  · have hj' : 0 ≠ j := Ne.symm hj
    simp only [hj, hj', ite_false, sub_zero, zero_add]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Differentiating the physical drift gives the exact second-coefficient
readout needed for its formal transpose. -/
theorem surfaceDevelopingPhysicalDrift_diagonalDeriv (p h : ℝ)
    (B : Fin 2 → Fin 2 → M → ℝ) (ℓ : Fin 2 → M → ℝ)
    (hB : ∀ i j, Smooth (B i j)) (hℓ : ∀ i, Smooth (ℓ i))
    (hD : ∀ k i j, Smooth (D k (B i j))) (j : Fin 2) (x : M) :
    D j (surfaceDevelopingPhysicalDrift κ p h B ℓ j) x =
      correctionPhysicalDriftDiagonalDeriv p h (fun i k => B i k x)
        (fun l i k => D l (B i k) x) (fun m l i k => D m (D l (B i k)) x)
        (fun i => ℓ i x) (fun k i => D k (ℓ i) x) j := by
  let F (i : Fin 2) := D i (B i j) + ℓ i * B i j
  have hF (i : Fin 2) : Smooth (F i) := (hD i i j).add ((hℓ i).mul (hB i j))
  have hb : Smooth ((p / h) • B 0 j) := (contMDiff_const (c := p / h)).mul (hB 0 j)
  change D j ((p / h) • B 0 j + ∑ i, F i) x = _
  rw [Fin.sum_univ_two, surfaceDevelopingDualDerivative_add κ j hb ((hF 0).add (hF 1)),
    surfaceDevelopingDualDerivative_const_smul κ j (p / h) (hB 0 j),
    surfaceDevelopingDualDerivative_add κ j (hF 0) (hF 1)]
  have hFi (i : Fin 2) : D j (F i) = D j (D i (B i j)) +
      (ℓ i * D j (B i j) + B i j * D j (ℓ i)) := by
    rw [show F i = D i (B i j) + ℓ i * B i j from rfl,
      surfaceDevelopingDualDerivative_add κ j (hD i i j) ((hℓ i).mul (hB i j)),
      surfaceDevelopingDualDerivative_mul κ j (hℓ i) (hB i j)]
  simp only [hFi, correctionPhysicalDriftDiagonalDeriv, Fin.sum_univ_two, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingPhysicalDrift_eq
#print axioms PLaplaceGenus.surfaceDevelopingPhysicalDrift_diagonalDeriv
