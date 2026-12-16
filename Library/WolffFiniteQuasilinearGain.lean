import WolffFiniteQuasilinearFluxSplit

noncomputable section

set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti TauCeti.PDE Metric
open scoped ContDiff Gradient InnerProductSpace Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "L" => E →L[ℝ] E

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The exact differentiated flux equations give one additional
derivative of the same scalar at every finite order k + 1 ≥ 3. -/
theorem contDiffOn_finite_gain_of_weak_quasilinearFlux
    {k : ℕ} (hk : 2 ≤ k) {W : Opens E} {z : E} {r : ℝ} (hr : 0 < r)
    (hBall : closedBall z (4 * r) ⊆ W)
    {a : E → X} (ha : ContDiffOn ℝ (k + 2 : ℕ) a W)
    {u : E → ℝ} (hu : ContDiffOn ℝ (k + 1 : ℕ) u W)
    {F : X × E → E} {S : Set (X × E)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ (k + 2 : ℕ) F S)
    (hMaps : MapsTo (fun y => (a y, ∇ u y)) W S)
    {lo hi : ℝ}
    (hEll : UniformlyEllipticOn (closedBall z (4 * r))
      (fun y => linearDivergenceMatrix (quasilinearPrincipal F (a y, ∇ u y))) lo hi)
    (hWeak : ∀ φ : 𝓓(W, ℝ), ∫ y in (W : Set E), fderiv ℝ (φ : E → ℝ) y
      (F (a y, ∇ u y)) = 0) :
    ContDiffOn ℝ (k + 2 : ℕ) u (ball z (r / 8)) := by
  let Z (x : E) := (a x, ∇ u x)
  let A (x : E) : L := quasilinearPrincipal F (Z x)
  let B := quasilinearLowerJetsRead k a u
  let Ψ := quasilinearBasisWordSource F (show 0 < k by omega)
  let T : Set (QuasilinearLowerJets X k × ((Fin k → Fin 2) → ℝ)) :=
    (fun y => y.1.1) ⁻¹' S
  have hT : IsOpen T := hS.preimage (continuous_fst.comp continuous_fst)
  have hha : ContDiffOn ℝ (k : ℕ∞ω) a W := ha.of_le (by simp)
  have hhF : ContDiffOn ℝ (k : ℕ∞ω) F S := hF.of_le (by simp)
  have hGrad : ContDiffOn ℝ (k : ℕ∞ω) (∇ u) W :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen W.isOpen (by simp))
  have hZ : ContDiffOn ℝ (k : ℕ∞ω) Z W := hha.prodMk hGrad
  have hZ₂ : ContDiffOn ℝ 2 Z W := hZ.of_le (by exact_mod_cast hk)
  have hDF : ContDiffOn ℝ 2 (fderiv ℝ F) S :=
    hF.fderiv_of_isOpen hS (by exact_mod_cast (show 2 + 1 ≤ k + 2 by omega))
  have hA : ContDiffOn ℝ 2 A W :=
    (hDF.comp hZ₂ hMaps).clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ X E))
  have hB : ContDiffOn ℝ 2 B W := by
    have hA₂ := contDiffOn_basisWordJetsRead (k + 1) 2 (by simpa using ha)
    have hG₂ := contDiffOn_basisWordJetsRead (k - 1) 2
      (by rw [show k - 1 - 1 + 2 = k from by omega]; exact hGrad)
    exact hZ₂.prodMk (hA₂.prodMk hG₂)
  have hΨ (i : Fin k → Fin 2) : ContDiffOn ℝ 2 (Ψ i) T :=
    contDiffOn_quasilinearBasisWordSource (by omega) hS hF i
  have hM : MapsTo (fun x => (B x, fun i => basisWordDerivative i u x)) W T :=
    fun x hx => hMaps hx
  refine contDiffOn_finite_gain_of_basisWord_fluxSplit k hr hBall hu (hhF.comp hZ hMaps)
    hWeak hEll hA hB Ψ hT hΨ hM ?_
  intro i x hx
  exact quasilinearBasisWord_fluxSplit (by omega) hha hu hS hhF hMaps i hx

#print axioms contDiffOn_finite_gain_of_weak_quasilinearFlux
end PLaplaceGenus.Wolff
