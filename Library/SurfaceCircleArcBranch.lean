import SurfaceMeasuredFaceCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus

/-- The standard positive angular parameter followed by a supplied circle
local diffeomorphism is a local homeomorphism on every real branch. -/
theorem isLocalHomeomorph_standardCircleParameter
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    (e : Circle → N) (he : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ e) :
    IsLocalHomeomorph (fun t : ℝ => e (Circle.exp ((2 * Real.pi) * t))) := by
  let scale := Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)
  exact he.isLocalHomeomorph.comp (isLocalHomeomorph_circleExp.comp scale.isLocalHomeomorph)

/-- Restrict a branch of the actual circle parameter to any open face
contained in the branch image. Its parameter set and inverse are chosen
from that branch alone. -/
theorem exists_circleParameter_arcOfWindow
    {N : Type*} [TopologicalSpace N] (Q : ℝ → N) (hQ : Continuous Q)
    (b : OpenPartialHomeomorph ℝ N) (hb : EqOn Q b b.source)
    {W : Set N} (hW : IsOpen W) (hWb : W ⊆ b.target) :
    ∃ (T : Set ℝ) (inv : N → ℝ), IsOpen T ∧ InjOn Q T ∧ Q '' T = W ∧
      ContinuousOn inv W ∧ MapsTo inv W T ∧ LeftInvOn inv Q T := by
  let T := b.source ∩ Q ⁻¹' W
  refine ⟨T, b.symm, b.open_source.inter (hW.preimage hQ), ?_, ?_, b.symm.continuousOn.mono hWb, ?_, ?_⟩
  · intro t ht u hu he
    exact b.injOn ht.1 hu.1 ((hb ht.1).symm.trans (he.trans (hb hu.1)))
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.2
    · intro hx
      have hs := b.map_target (hWb hx)
      have he : Q (b.symm x) = x := (hb hs).trans (b.right_inv (hWb hx))
      exact ⟨b.symm x, ⟨hs, by change Q (b.symm x) ∈ W; rwa [he]⟩, he⟩
  · intro x hx
    have hs := b.map_target (hWb hx)
    exact ⟨hs, by change Q (b.symm x) ∈ W; rwa [(hb hs).trans (b.right_inv (hWb hx))]⟩
  · intro t ht
    rw [hb ht.1, b.left_inv ht.1]

/-- A positively oriented parameter traverses each period once, including
the chosen right endpoint. This read also works across the usual cut. -/
theorem injOn_standardCircleParameter_period
    {N : Type*} (e : Circle → N) (he : Injective e) (b : ℝ) :
    InjOn (fun t : ℝ => e (Circle.exp ((2 * Real.pi) * t))) (Ioc b (b + 1)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hInj := Circle.exp_injOn_Ioc (a := (2 * Real.pi) * b)
    (b := (2 * Real.pi) * (b + 1)) (by ring_nf; exact le_rfl)
  intro x hx y hy hxy
  have hx' : (2 * Real.pi) * x ∈ Ioc ((2 * Real.pi) * b) ((2 * Real.pi) * (b + 1)) :=
    ⟨mul_lt_mul_of_pos_left hx.1 hpi, mul_le_mul_of_nonneg_left hx.2 hpi.le⟩
  have hy' : (2 * Real.pi) * y ∈ Ioc ((2 * Real.pi) * b) ((2 * Real.pi) * (b + 1)) :=
    ⟨mul_lt_mul_of_pos_left hy.1 hpi, mul_le_mul_of_nonneg_left hy.2 hpi.le⟩
  exact mul_left_cancel₀ hpi.ne' (hInj hx' hy' (he hxy))

#print axioms injOn_standardCircleParameter_period
#print axioms isLocalHomeomorph_standardCircleParameter
#print axioms exists_circleParameter_arcOfWindow

end PLaplaceGenus
