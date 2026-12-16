import MatrixLp
import ReflectionValueLp
import ReflectionMixedScaling
open MeasureTheory Set
open scoped ENNReal
namespace PLaplaceGenus

/-- A single weak Hessian matrix entry is L² when its positive-side derivative
is L² and the negative branch has the given two-scale formula. -/
theorem reflectedHessianRow_memLp (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (d e : ℝ × ℝ) (a b : ℝ)
    (hpos : Integrable (fun z => directionalDeriv e (directionalDeriv d u) z ^ 2)
      ((volume.restrict (Ioi 0)).prod volume))
    (hbranch : ∀ z, directionalDeriv e (directionalDeriv d (normalReflectedBranch u)) z =
      a * directionalDeriv e (directionalDeriv d u) (-z.1,z.2) +
      b * directionalDeriv e (directionalDeriv d u) (-(2*z.1),z.2)) :
    MemLp (fun x : ReflectionPlane => reflectedHessianRow u d x.ofLp e) 2
      ((volume : Measure ReflectionPlane).restrict (⊤ : TopologicalSpace.Opens ReflectionPlane)) := by
  let f := directionalDeriv e (directionalDeriv d u)
  have hf : Continuous f := (directionalDeriv_smooth e _ (directionalDeriv_smooth d u hu)).continuous
  obtain ⟨hm, _⟩ := twoScaleScalar_memLp_bound f hf a b hpos
  have heq : twoScaleScalar f a b = fun z => reflectedHessianRow u d z e := by
    funext z
    by_cases hz : 0 < z.1
    · simp [twoScaleScalar, reflectedHessianRow, directionalDeriv, f, hz]
    · simpa [twoScaleScalar, reflectedHessianRow, directionalDeriv, f, hz] using (hbranch z).symm
  rw [heq] at hm
  have ht := hm.comp_measurePreserving (WithLp.volume_preserving_ofLp ℝ ℝ)
  convert ht using 1
  · rfl
  · simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- The actual piecewise Hessian is L² on the full plane if all four original
coordinate second derivatives are L² on the positive half-plane. -/
theorem reflectedHessian_memLp (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (h00 : Integrable (fun z => directionalDeriv (1,0) (directionalDeriv (1,0) u) z ^ 2)
      ((volume.restrict (Ioi 0)).prod volume))
    (h01 : Integrable (fun z => directionalDeriv (0,1) (directionalDeriv (1,0) u) z ^ 2)
      ((volume.restrict (Ioi 0)).prod volume))
    (h10 : Integrable (fun z => directionalDeriv (1,0) (directionalDeriv (0,1) u) z ^ 2)
      ((volume.restrict (Ioi 0)).prod volume))
    (h11 : Integrable (fun z => directionalDeriv (0,1) (directionalDeriv (0,1) u) z ^ 2)
      ((volume.restrict (Ioi 0)).prod volume)) :
    MemLp (reflectedHessian u) 2
      ((volume : Measure ReflectionPlane).restrict (⊤ : TopologicalSpace.Opens ReflectionPlane)) := by
  apply memLp_operator_of_four_entries
  · have hh := reflectedHessianRow_memLp u hu (1,0) (1,0) 3 (-8) h00 (by
      intro z
      have h := normalReflectedBranch_normal_second u hu z
      linarith)
    simpa [reflectedHessian, normalUnit] using hh
  · have hh := reflectedHessianRow_memLp u hu (1,0) (0,1) (-3) 4 h01
      (normalReflectedBranch_tangential_normal u hu)
    simpa [reflectedHessian, tangentUnit] using hh
  · have hh := reflectedHessianRow_memLp u hu (0,1) (1,0) (-3) 4 h10
      (normalReflectedBranch_normal_tangential u hu 1)
    simpa [reflectedHessian, normalUnit] using hh
  · have hh := reflectedHessianRow_memLp u hu (0,1) (0,1) 3 (-2) h11 (by
      intro z
      have h := normalReflectedBranch_tangential_second u hu 1 1 z
      linarith)
    simpa [reflectedHessian, tangentUnit] using hh

#print axioms reflectedHessianRow_memLp
#print axioms reflectedHessian_memLp
end PLaplaceGenus
