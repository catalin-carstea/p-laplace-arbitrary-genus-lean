import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! The trace quotient for the weak current in Section 2. The interior flux
is a continuous linear functional in the test function at a fixed solution. -/

namespace PLaplaceGenus

section BoundaryCurrent

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
variable (V₀ : Submodule ℝ V)

/-- The test trace is a class of interior tests modulo those of zero trace. -/
abbrev BoundaryTrace := V ⧸ V₀

/-- A fixed interior flux is weakly divergence-free when it vanishes on
every zero-trace test. -/
def IsWeakSolution (flux : V →L[ℝ] ℝ) : Prop := V₀ ≤ flux.ker

/-- The weak current as a continuous functional on the trace quotient. -/
def boundaryCurrent (flux : V →L[ℝ] ℝ) (hflux : IsWeakSolution V₀ flux) :
    BoundaryTrace V₀ →L[ℝ] ℝ :=
  V₀.liftQL flux hflux

/-- Every test lift yields the same pairing with the weak current. -/
@[simp]
theorem boundaryCurrent_apply_lift (flux : V →L[ℝ] ℝ)
    (hflux : IsWeakSolution V₀ flux) (w : V) :
    boundaryCurrent V₀ flux hflux (V₀.mkQ w) = flux w := rfl

/-- A weak current is uniquely specified by its values on lifted tests. -/
theorem boundaryCurrent_unique (flux : V →L[ℝ] ℝ)
    (hflux : IsWeakSolution V₀ flux) (current : BoundaryTrace V₀ →L[ℝ] ℝ)
    (hcurrent : ∀ w, current (V₀.mkQ w) = flux w) :
    current = boundaryCurrent V₀ flux hflux := by
  ext f
  obtain ⟨w, rfl⟩ := V₀.mkQ_surjective f
  exact hcurrent w

/-- Conversely, a flux specified by a functional of the trace vanishes on
zero-trace tests. -/
theorem isWeakSolution_of_lift_formula (flux : V →L[ℝ] ℝ)
    (current : BoundaryTrace V₀ →L[ℝ] ℝ)
    (hcurrent : ∀ w, current (V₀.mkQ w) = flux w) :
    IsWeakSolution V₀ flux := by
  intro w hw
  change flux w = 0
  have hz : V₀.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero V₀).2 hw
  rw [← hcurrent, hz, map_zero]

end BoundaryCurrent

section TraceLift

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- With a continuous right inverse to the trace, the weak current can be
evaluated by composing with that lift. -/
theorem boundaryCurrent_comp_trace (trace : V →L[ℝ] X) (lift : X →L[ℝ] V)
    (hlift : Function.RightInverse lift trace) (flux : V →L[ℝ] ℝ)
    (hflux : IsWeakSolution trace.ker flux) (w : V) :
    (flux.comp lift) (trace w) = flux w := by
  have hz : trace (lift (trace w) - w) = 0 := by simp [hlift (trace w)]
  have hf : flux (lift (trace w) - w) = 0 := hflux hz
  simpa only [ContinuousLinearMap.comp_apply, map_sub, sub_eq_zero] using hf

/-- A continuous trace with a continuous right inverse carries a unique
weak current whenever the flux vanishes on zero-trace tests. -/
theorem existsUnique_boundaryCurrent_of_rightInverse
    (trace : V →L[ℝ] X) (lift : X →L[ℝ] V)
    (hlift : Function.RightInverse lift trace) (flux : V →L[ℝ] ℝ)
    (hflux : IsWeakSolution trace.ker flux) :
    ∃! current : X →L[ℝ] ℝ, current.comp trace = flux := by
  refine ⟨flux.comp lift, ?_, ?_⟩
  · ext w
    exact boundaryCurrent_comp_trace trace lift hlift flux hflux w
  · intro current hcurrent
    ext x
    have hx := DFunLike.congr_fun hcurrent (lift x)
    simpa only [ContinuousLinearMap.comp_apply, hlift x] using hx

end TraceLift

section BoundedLift

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Given the interior flux estimate, a bounded lift gives the boundary
operator norm estimate in Proposition 2.1. -/
theorem norm_boundaryCurrent_comp_lift_le (lift : X →L[ℝ] V) (flux : V →L[ℝ] ℝ)
    {bound : ℝ} (hbound : ‖flux‖ ≤ bound) :
    ‖flux.comp lift‖ ≤ bound * ‖lift‖ :=
  (ContinuousLinearMap.opNorm_comp_le flux lift).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg lift))

end BoundedLift

end PLaplaceGenus
