import StandardBoundaryCircle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

open Function Set unitInterval

namespace PLaplaceGenus

/-- The real angular parameter has the same unit period on every arc. -/
theorem periodic_standardBoundaryCircle : Periodic standardBoundaryCircle 1 := by
  intro t
  unfold standardBoundaryCircle
  rw [mul_add,mul_one,Circle.periodic_exp]

/-- Two real parameters of the same circle point differ by an integer. -/
theorem standardBoundaryCircle_eq_parameter_shift {t t' : ℝ}
    (h : standardBoundaryCircle t' = standardBoundaryCircle t) :
    ∃ m : ℤ, t' = t + m := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨m,mul_left_cancel₀ hπ ?_⟩
  rw [hm]
  ring

/-- A closed parameter period reaches every point, including the seam. -/
theorem standardBoundaryCircle_surj_unitInterval :
    Surjective (fun t : I => standardBoundaryCircle t) := by
  intro z
  by_cases hz : z = 1
  · exact ⟨0,by simp [hz,standardBoundaryCircle]⟩
  · obtain ⟨t,ht,rfl⟩ := (by
      rw [standardBoundaryCircle_image]
      exact hz : z ∈ standardBoundaryCircle '' Ioo (0 : ℝ) 1)
    exact ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,rfl⟩

/-- Translating a differentiable periodic parametrization preserves
its derivative, so the real arc lifts give a single circle read. -/
theorem periodic_boundaryDerivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {c : ℝ} (hf : Periodic f c) (hd : Differentiable ℝ f) :
    Periodic (deriv f) c := by
  intro t
  have hEq : (fun y : ℝ => f (y+c)) = f := funext hf
  have hShift : HasDerivAt (fun y : ℝ => y + c) 1 t := (hasDerivAt_id t).add_const c
  have hLift : HasDerivAt (fun y : ℝ => f (y+c)) ((1 : ℝ) • deriv f (t+c)) t :=
    (hd (t+c)).hasDerivAt.scomp t hShift
  rw [hEq, one_smul] at hLift
  exact hLift.deriv.symm

/-- Every covered physical boundary point can be read in one of the
local real arcs of its own component. -/
theorem exists_component_parameter_arc
    {κ ι B : Type*} (e : κ → Circle → B) (he : ∀ i, Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (component : ι → κ) (arc : ι → Set ℝ) (window : ι → Set B)
    (hArc : ∀ a, (e (component a) ∘ standardBoundaryCircle) '' (arc a) = window a)
    (hCover : (univ : Set B) ⊆ ⋃ a, window a) (i : κ) (t : ℝ) :
    ∃ (a : ι) (t' : ℝ), t' ∈ arc a ∧ component a = i ∧
      e (component a) (standardBoundaryCircle t') = e i (standardBoundaryCircle t) ∧
      ∃ m : ℤ, t' = t + m := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hCover (mem_univ (e i (standardBoundaryCircle t))))
  obtain ⟨t',ht',hPoint⟩ := (hArc a).symm ▸ ha
  have hi : component a = i := by
    by_contra hne
    exact disjoint_left.mp (hd hne) ⟨standardBoundaryCircle t',hPoint⟩ (mem_range_self _)
  refine ⟨a,t',ht',hi,hPoint,?_⟩
  exact standardBoundaryCircle_eq_parameter_shift (he i (by simpa only [comp_apply,hi] using hPoint))

end PLaplaceGenus

#print axioms PLaplaceGenus.periodic_standardBoundaryCircle
#print axioms PLaplaceGenus.standardBoundaryCircle_eq_parameter_shift
#print axioms PLaplaceGenus.standardBoundaryCircle_surj_unitInterval
#print axioms PLaplaceGenus.periodic_boundaryDerivative
#print axioms PLaplaceGenus.exists_component_parameter_arc
