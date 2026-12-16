import SurfaceCGOPair
import PhaseCriticalCountable
import ConformalFactorExtension

/-!
# Scalar recovery assembly: the realization premise (shared statement)

`HolomorphicInterpolationBasic` (Lemma 4, the amplitude) and `CauchyOperatorIntegralChart`
(Lemma 3 integral estimates, used by Lemma 12) both declare
`PLaplaceGenus.HolChartFamily.deriv_transition_ne_zero`, so no module can import both sides.
This file states, in terms available to both sides, the output of the Lemma 4 side:

`PhaseAmplitudePremise hA N` : for every push-in `ψ` with an extended density `Q` on `U ⊇ ψ M`,
there is a phase `f : M → ℂ` (holomorphic on the conformal interior, smooth up to the boundary,
locally constant at no interior point) such that, at every interior point `p` with finite fiber
and `f p ∉ f(∂M)`, there is a connected CGO surface `Y' = ConformalOpen hA Q'` (`Q'` agreeing with
the pushed density on `ψ M°`), a compact `X ⊆ Y'` with `ψ M ⊆ interior X`, `Xᶜ ≠ ∅`, a finite
holomorphic chart family `F` covering `X`, a function `hY` holomorphic in every chart of `F` with
`hY ∘ ψ = f` and `(hY - f p)^D` oscillating for `D ≥ 1`, and the Lemma 4 amplitude `aY`
(holomorphic in every chart of `F`, `|aY (ψ p)| = 1`, `aY ∘ ψ = 0` at the other fiber points).
-/

open Set Filter Function TopologicalSpace Topology
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

open SurfacePushIn

/-- **The Lemma 4 side, for one push-in.** -/
def PhaseAmplitudeRealization (hA : OrientedSurfaceCover c) (N : InteriorConformalDensity c)
    {ψ : M → M} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ) : Prop :=
  ∃ f : M → ℂ,
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ConformalInterior hA N => f x.val) ∧
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f ∧
    (∀ p ∈ (𝓡∂ 2).interior M, ¬ ∀ᶠ q in 𝓝 p, f q = f p) ∧
    ∀ p ∈ (𝓡∂ 2).interior M, {x | f x = f p}.Finite → f p ∉ f '' (𝓡∂ 2).boundary M →
      ∃ (U' : Opens M) (hU' : range ψ ⊆ (U' : Set M)) (Q' : OpenConformalDensity c U'),
        (∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
          Q'.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q) ∧
        ConnectedSpace (ConformalOpen hA Q') ∧
        ∃ (X : Set (ConformalOpen hA Q')) (n : ℕ)
          (F : HolChartFamily (ConformalOpen hA Q') (Fin n)),
          IsCompact X ∧ F.covers X ∧ (Xᶜ).Nonempty ∧ (∀ x, toY hA hU' x ∈ interior X) ∧
          ∃ hY aY : ConformalOpen hA Q' → ℂ,
            (∀ j, DifferentiableOn ℂ (F.ofFun hY j) (F.chart j).target) ∧
            (∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target) ∧
            (∀ D : ℕ, 1 ≤ D → F.IsOscillatingPhase X (fun y => (hY y - f p) ^ D)) ∧
            (∀ x, hY (toY hA hU' x) = f x) ∧
            Continuous (fun x => aY (toY hA hU' x)) ∧
            ‖aY (toY hA hU' p)‖ = 1 ∧ ∀ x, f x = f p → x ≠ p → aY (toY hA hU' x) = 0

/-- **The Lemma 4 side, for every push-in with an extended density.** -/
def PhaseAmplitudePremise (hA : OrientedSurfaceCover c) (N : InteriorConformalDensity c) :
    Prop :=
  ∀ (ψ : M → M) (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ),
    IsClosedEmbedding ψ → interior (range ψ) = ψ '' (𝓡∂ 2).interior M →
    ∀ (U : Opens M), range ψ ⊆ (U : Set M) → ∀ Q : OpenConformalDensity c U,
      (∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
        Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q) →
      PhaseAmplitudeRealization hA N hψ hinj hint hbij hor

end PLaplaceGenus

#print axioms PLaplaceGenus.PhaseAmplitudePremise
