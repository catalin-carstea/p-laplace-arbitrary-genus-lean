import SurfaceDevelopingPhysicalDrift

noncomputable section

open Set Function Matrix
open scoped ContDiff Manifold BigOperators

namespace PLaplaceGenus

open Wolff RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (κ : M → ChartPlane)

local notation "D" => surfaceDevelopingDualDerivative κ
local notation "Smooth" => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞

omit [IsManifold (𝓡∂ 2) ∞ M] in
set_option maxHeartbeats 1800000 in
/-- The actual differentiated coefficients of the physical correction
operator have the three scaled adjoint errors. -/
theorem surfaceDevelopingPhysicalCoefficients_readout (p h : ℝ) (hh : h ≠ 0)
    (B E : Fin 2 → Fin 2 → M → ℝ) (ℓ : Fin 2 → M → ℝ)
    (hE : ∀ x, Matrix.of (fun i j => B i j x) - (1 : Mat₂) = h • Matrix.of (fun i j => E i j x))
    (hSym : ∀ i j, B i j = B j i)
    (hB : ∀ i j, Smooth (B i j)) (hℓ : ∀ i, Smooth (ℓ i))
    (hD : ∀ k i j, Smooth (D k (B i j))) :
    let Bx (x : M) : Mat₂ := fun i j => B i j x
    let Ex (x : M) : Mat₂ := fun i j => E i j x
    let Dx (x : M) (k : Fin 2) : Mat₂ := fun i j => D k (B i j) x
    let ℓx (x : M) : Covector := fun i => ℓ i x
    let ℓdx (x : M) (k : Fin 2) : Covector := fun i => D k (ℓ i) x
    let b := surfaceDevelopingPhysicalDrift κ p h B ℓ
    let d (x : M) := correctionPhysicalMass p h (Bx x) (Dx x) (ℓx x)
    let r₁ (j : Fin 2) (x : M) := h * correctionAdjointDriftFactor p (Ex x) (Bx x) (Dx x) (ℓx x) j
    let r₀ (x : M) := h * correctionAdjointMassFactor p h (Ex x) (Bx x) (Dx x) (ℓx x) (ℓdx x)
    (∀ i j x, B i j x = (if i = j then 1 else 0) + h * E i j x) ∧
    (∀ j x, (∑ i, (D i (B j i) x + D i (B i j) x)) - b j x =
      (if j = 0 then -(p / h) else 0) + r₁ j x / h) ∧
    (∀ x, (∑ i, ∑ j, D j (D i (B i j)) x) -
      (∑ j, D j (b j) x) + d x = (p - 1) / h^2 + r₀ x / h^2) := by
  intro Bx Ex Dx ℓx ℓdx b d r₁ r₀
  let DDx (x : M) (k l : Fin 2) : Mat₂ := fun i j => D k (D l (B i j)) x
  have hDS (x : M) (k i j : Fin 2) : Dx x k i j = Dx x k j i :=
    congrArg (fun f => D k f x) (hSym i j)
  have hRead (x : M) := correctionPhysicalAdjoint_coefficients p h hh (Ex x) (Bx x)
    (hE x) (Dx x) (hDS x) (DDx x) (ℓx x) (ℓdx x)
  refine ⟨fun i j x => (hRead x).1 i j, ?_, ?_⟩
  · intro j x
    change _ - surfaceDevelopingPhysicalDrift κ p h B ℓ j x = _
    rw [surfaceDevelopingPhysicalDrift_eq]
    exact (hRead x).2.1 j
  · intro x
    have hb (j : Fin 2) := surfaceDevelopingPhysicalDrift_diagonalDeriv κ p h B ℓ hB hℓ hD j x
    change (∑ i, ∑ j, D j (D i (B i j)) x) -
      (∑ j, D j (surfaceDevelopingPhysicalDrift κ p h B ℓ j) x) + d x = _
    simp_rw [hb]
    exact (hRead x).2.2

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingPhysicalCoefficients_readout
