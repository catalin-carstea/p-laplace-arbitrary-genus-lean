import WolffConformalNeighborhood
import WolffSolveSignedCarrierCaller

noncomputable section

set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

open Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Manifold Matrix

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)] [ConnectedSpace M]

/-- Given the smooth conformal developing immersion, the Wolff solution
is smooth and noncritical on an actual open ambient neighborhood and
has zero divergence in the original conformal metric. -/
theorem Data.exists_noncritical_conformalNeighborhood
    (d : Data M) {p : ℝ} (hp : 1 < p)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (σ logFactor : U → ℝ) (hσ : ContMDiff IA IR ∞ σ) (hσpos : ∀ y, 0 < σ y)
    (hlogFactor : ContMDiff IA IR ∞ logFactor) :
    ∃ (W : Opens d.Space) (hWU : W ≤ U) (u : W → ℝ),
      range d.inclusion ⊆ W ∧ ContMDiff IA IR ∞ u ∧ (∀ y, mfderiv IA IR u y ≠ 0) ∧
      let l (y : W) : U := ⟨y.val,hWU y.property⟩
      ∀ (O : Opens E) (r : E → W), ContMDiffOn IA IA ∞ r O →
        let P (q : E) := euclideanJacobian (fderiv ℝ (κ ∘ l ∘ r) q)
        (∀ q ∈ O, 0 < (P q).det) →
        let G (q : E) := Real.exp (2 * logFactor (l (r q))) • ((P q)ᵀ * P q)
        ∀ q ∈ O, coordinateDivergence (fun z => WithLp.toLp 2
          (σ (l (r z)) • fluxVector p (G z) (WithLp.ofLp (gradient (u ∘ r) z)))) q = 0 := by
  let γ (y : U) := σ y * Real.exp ((2-p) * logFactor y)
  have hγ : ContMDiff IA IR ∞ γ :=
    hσ.mul (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hlogFactor))
  have hγpos (y : U) : 0 < γ y := mul_pos (hσpos y) (Real.exp_pos _)
  have hSol : d.SignedCarrierSolution p U κ γ :=
    d.exists_solveSignedCarrier hp U hU κ hκ hImm γ hγ hγpos
  exact d.exists_noncritical_conformalNeighborhood_of_signedCarrier hp U κ σ logFactor hSol

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_noncritical_conformalNeighborhood
