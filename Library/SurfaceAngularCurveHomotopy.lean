import SurfaceAngularCollarSmoothing
import SurfacePositiveCircleIndex
import Proof.ComplexSegmentWinding

noncomputable section

open Set Function Metric Complex unitInterval
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M]

/-- Transfer winding through a nonvanishing segment on an ambient loop. -/
theorem closedCurve_winding_eq_of_segment
    (c : C(I,M)) (hc : c 0 = c 1)
    (f g : M → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hsegment : ∀ s t : I, f (c t) + (s : ℝ) • (g (c t) - f (c t)) ≠ 0)
    {z : Circle} (η : Path z z)
    (hη : ∀ t, (η t : ℂ) = g (c t) / ‖g (c t)‖) :
    ∃ (w : Circle) (γ : Path w w),
      (∀ t, (γ t : ℂ) = f (c t) / ‖f (c t)‖) ∧ circleWinding γ = circleWinding η := by
  let a : C(I, ℂ) := ⟨f ∘ c, hf.comp c.continuous⟩
  let b : C(I, ℂ) := ⟨g ∘ c, hg.comp c.continuous⟩
  obtain ⟨_, _, γ, η', hγ, hη', hwind⟩ := complex_segment_winding_eq a b
    (congrArg f hc) (congrArg g hc) hsegment
  exact ⟨_, γ, hγ, hwind.trans (circleWinding_eq_of_pointwise_eq η' η
    (fun t => Subtype.ext ((hη' t).trans (hη t).symm)))⟩

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The positively parametrized circle used by the local index formula. -/
def surfaceIndexCircle (x : M) (r t : ℝ) : M :=
  let J := extChartAt (𝓡∂ 2) x
  J.symm (euclideanTwoToComplex.symm
    (circleMap (euclideanTwoToComplex (J x)) r ((2 * Real.pi) * t - Real.pi)))

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.continuous_surfaceIndexCircle {x : M}
    (d : InteriorCoordinateDisk x) (hd : d.chart = chartAt (EuclideanHalfSpace 2) x)
    {r : ℝ} (hr : 0 < r) (hrd : r < d.radius) : Continuous (surfaceIndexCircle x r) := by
  let J := extChartAt (𝓡∂ 2) x
  let c := euclideanTwoToComplex (J x)
  let q (t : ℝ) := euclideanTwoToComplex.symm (circleMap c r ((2 * Real.pi) * t - Real.pi))
  have hq : Continuous q := by
    apply euclideanTwoToComplex.symm.continuous.comp
    exact (continuous_circleMap c r).comp (by fun_prop)
  have hmem (t : ℝ) : q t ∈ J.target := by
    have hdist : ‖circleMap c r ((2 * Real.pi) * t - Real.pi) - c‖ ≤ r := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hr.le]
    exact interior_subset (d.complex_point_in_disk hd hrd hdist).1
  exact (continuousOn_extChartAt_symm x).comp_continuous hq hmem

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceIndexCircle_endpoints (x : M) (r : ℝ) :
    surfaceIndexCircle x r 0 = surfaceIndexCircle x r 1 := by
  let J := extChartAt (𝓡∂ 2) x
  let c := euclideanTwoToComplex (J x)
  change J.symm (euclideanTwoToComplex.symm (circleMap c r ((2 * Real.pi) * 0 - Real.pi))) =
    J.symm (euclideanTwoToComplex.symm (circleMap c r ((2 * Real.pi) * 1 - Real.pi)))
  apply congrArg (J.symm ∘ euclideanTwoToComplex.symm)
  rw [mul_zero, zero_sub, mul_one, sub_eq_neg_add]
  exact ((periodic_circleMap c r) (-Real.pi)).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.closedCurve_winding_eq_of_segment
#print axioms PLaplaceGenus.InteriorCoordinateDisk.continuous_surfaceIndexCircle
#print axioms PLaplaceGenus.surfaceIndexCircle_endpoints
