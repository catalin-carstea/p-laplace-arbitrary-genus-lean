import SurfaceBoundaryNoncriticalTransfer
import BoundaryPositiveComponentParametrizations
import SurfaceInteriorConnected
import IsolatedCriticalSet

noncomputable section

open Bundle Set Function Filter TauCeti Complex unitInterval
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) :=
  isManifold_boundary M

set_option maxHeartbeats 4500000 in
/-- A nonvanishing boundary homotopy transfers noncriticality to a continuous
field with isolated nonflat zeros of negative index on the interior. -/
theorem surfaceNoncritical_of_boundary_segment_of_isolated_nonflat_indices
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (a b : M → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hrega : ∀ x ∈ (𝓡∂ 2).interior M, a x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 a x)
    (hregb : ∀ x ∈ (𝓡∂ 2).interior M, b x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 b x)
    (ha₀ : ∀ x, a x ≠ 0)
    {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ 2).interior M) (hb₀ : b x₀ ≠ 0)
    (hiso : ∀ x ∈ (𝓡∂ 2).interior M, b x = 0 →
      (¬ ∀ᶠ y in 𝓝 x, b y = 0) → ∀ᶠ y in 𝓝 x, b y = 0 → y = x)
    (hseg : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ t : I, a x + (t : ℝ) • (b x - a x) ≠ 0)
    (hindex : ∀ x, b x = 0 → (¬ ∀ᶠ y in 𝓝 x, b y = 0) → ∀ (d : InteriorCoordinateDisk x),
      d.chart = chartAt (EuclideanHalfSpace 2) x →
      d.closedDisk ∩ {y | b y = 0} = {x} →
      ∀ (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2)), o = Manifold.Orientation.mk l →
      ∀ r, 0 < r → r < d.radius → ∀ (z : Circle) (γ : Path z z),
        (∀ t : I, (γ t : ℂ) = b (surfaceIndexCircle x r t) / ‖b (surfaceIndexCircle x r t)‖) →
        ((l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
          (l.signAt x x : ℤ)) * circleWinding γ < 0) :
    ∀ x, b x ≠ 0 := by
  classical
  have hbint : {x | b x = 0} ⊆ (𝓡∂ 2).interior M := by
    intro x hx
    by_contra hx'
    have hxB : x ∈ (𝓡∂ 2).boundary M := by
      rw [← ModelWithCorners.compl_interior]
      exact hx'
    have hn := hseg x hxB (1 : I)
    apply hn
    simp [show b x = 0 from hx]
  have hflat := not_eventually_zero_of_isolated_nonflat
    (isPreconnected_manifoldInterior («I» := 𝓡∂ 2) (M := M)) b hb hiso hx₀ hb₀
  have hbfin : {x | b x = 0}.Finite := by
    simpa only [mem_univ, true_and] using
      finite_zeroSet_of_isolated_on_compact (K := (univ : Set M)) isCompact_univ b hb
        (fun x _ hx => hiso x (hbint hx) hx (hflat x (hbint hx)))
  let _ : CompactSpace ((𝓡∂ 2).boundary M) :=
    isCompact_iff_compactSpace.mp ((ModelWithCorners.isClosed_boundary («I» := 𝓡∂ 2) (n := ∞) (by simp)).isCompact)
  obtain ⟨inst, e, heinj, hedisj, hecover, hesmooth, hpos⟩ :=
    exists_positive_boundaryComponentParametrizations (Manifold.Orientation.mk lb)
  let _ := inst
  exact surfaceNoncritical_of_boundary_segment_of_negative_indices o lb hlb a b ha hb
    hrega hregb ha₀ hbfin hbint e heinj hedisj hecover hesmooth hpos hseg
    (fun x hx => hindex x hx (hflat x (hbint hx)))

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceNoncritical_of_boundary_segment_of_isolated_nonflat_indices
