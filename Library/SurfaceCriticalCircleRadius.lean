import SurfaceDiskRadii
import PuncturedDiskAngularShift
import BoundaryWindingIdentification

noncomputable section

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Filter TauCeti unitInterval
open scoped Manifold ContDiff Real Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "K" => euclideanTwoToComplex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Compare the positively parametrized angular-integration circle to
any smaller coordinate circle through the isolated zero's disk field. -/
theorem InteriorCoordinateDisk.circleWinding_eq_of_centered_radius
    {x : M} (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x)
    {f : M → ℂ} (hf : Continuous f)
    (hiso : D.closedDisk ∩ {y | f y = 0} = {x})
    {r s : ℝ} (hr : 0 < r) (hrD : r < D.radius) (hs : 0 < s) (hsD : s < D.radius)
    {z z' : Circle} (γ : Path z z) (η : Path z' z')
    (hγ : ∀ t : I, (γ t : ℂ) =
      (let J := extChartAt HS x
       let G := fun w : ℂ => f (J.symm (euclideanTwoToComplex.symm w))
       let z₀ := K (J x)
       let w := circleMap z₀ r ((2 * Real.pi) * (t : ℝ) - Real.pi)
       G w / ‖G w‖))
    (hη : ∀ t : I, (η t : ℂ) =
      (let J := extChartAt HS x
       let G := fun w : ℂ => f (J.symm (euclideanTwoToComplex.symm w))
       let z₀ := K (J x)
       let w := s • (circleTurn 1 t : ℂ) + z₀
       G w / ‖G w‖)) :
    circleWinding γ = circleWinding η := by
  let J := extChartAt HS x
  let z₀ := K (J x)
  let R := max r s
  have hRD : R < D.radius := max_lt hrD hsD
  let W := {w : ℂ | ‖w‖ ≤ R ∧ w ≠ 0}
  let P (w : ℂ) := euclideanTwoToComplex.symm (w + z₀)
  have hPc : Continuous P := euclideanTwoToComplex.symm.continuous.comp (continuous_id.add continuous_const)
  have hPd (w : ℂ) : ‖P w - J x‖ = ‖w‖ := by
    have h := euclideanTwoToComplex.norm_map (P w - J x)
    rw [map_sub, euclideanTwoToComplex.apply_symm_apply, add_sub_cancel_right] at h
    exact h.symm
  have hPt (w : W) : P w ∈ J.target :=
    interior_subset (D.complex_point_in_disk hD hRD (z := (w : ℂ) + z₀) (by
      change ‖(w : ℂ) + z₀ - z₀‖ ≤ R
      simpa only [add_sub_cancel_right] using w.property.1)).1
  have hPin (w : W) : J.symm (P w) ∈ D.openDisk :=
    (D.complex_point_in_disk hD hRD (z := (w : ℂ) + z₀) (by
      change ‖(w : ℂ) + z₀ - z₀‖ ≤ R
      simpa only [add_sub_cancel_right] using w.property.1)).2
  let G (w : W) := f (J.symm (P w))
  have hGc : Continuous G :=
    hf.comp ((continuousOn_extChartAt_symm x).comp_continuous
      (hPc.comp continuous_subtype_val) hPt)
  have hG0 (w : W) : G w ≠ 0 := by
    intro h
    have hw : J.symm (P w) = x := Set.mem_singleton_iff.mp
      (hiso ▸ (show J.symm (P w) ∈ D.closedDisk ∩ {y | f y = 0} from
        ⟨D.openDisk_subset_closedDisk (hPin w), h⟩))
    have hp : P w = J x := (J.right_inv (hPt w)).symm.trans (congrArg J hw)
    have hwp := hPd (w : ℂ)
    rw [hp, sub_self, norm_zero] at hwp
    exact w.property.2 (norm_eq_zero.mp hwp.symm)
  let F : C(W, Circle) := ⟨fun w => normalizeComplex (G w) (hG0 w),
    continuous_normalizeComplex G hGc hG0⟩
  have hphase := circleWinding_eq_puncturedDiskDirectionLoop_of_angle hr hs
    (le_max_left r s) (le_max_right r s) (-Real.pi) F γ (fun t => ?_)
  · exact hphase.trans (circleWinding_eq_of_values _ η (fun t => by
      apply Subtype.ext
      rw [hη]
      change (normalizeComplex (G (puncturedDiskCircle hs (le_max_right r s) t))
        (hG0 (puncturedDiskCircle hs (le_max_right r s) t)) : ℂ) = _
      rw [coe_normalizeComplex]
      rfl))
  · apply Subtype.ext
    rw [hγ, sub_eq_add_neg]
    simp only [F, ContinuousMap.coe_mk, coe_normalizeComplex, G, P, J, z₀, circleMap]
    rw [add_comm]
    simp only [zero_add]

end PLaplaceGenus

#print axioms PLaplaceGenus.InteriorCoordinateDisk.circleWinding_eq_of_centered_radius
