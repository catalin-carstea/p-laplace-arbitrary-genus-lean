import SurfaceChartLoopDegreeTransport
import SurfaceCriticalCircleRadius
import SurfaceBoundaryNoncriticalActualCircles

noncomputable section

open Filter Function Set Metric TauCeti unitInterval
open scoped Manifold ContDiff Topology Real

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Move a negative index from a reference-coordinate direction field
to every preferred-chart circle of the actual surface field. The
coordinate transition's determinant sign is exactly the correction
used in the global signed sum. -/
theorem preferredChart_signedWinding_lt_zero_of_referenceDirection
    {x : M} (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x)
    (b : M → ℂ) (hb : Continuous b)
    (hiso : D.closedDisk ∩ {y | b y = 0} = {x})
    {R S ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρS : ρ ≤ S)
    (F : C({z : ℂ | ‖z‖ ≤ S ∧ z ≠ 0}, Circle))
    (hNeg : circleWinding (puncturedDiskDirectionLoop hρ hρS F) < 0)
    (T : ℂ → ℂ) (hT : ContinuousOn T (closedBall (0 : ℂ) R)) (hT₀ : T 0 = 0)
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt T L 0) (hdet : (complexRealJacobian L).det ≠ 0)
    (hRead : ∀ z, ‖z‖ < R → ∀ (hzS : ‖T z‖ ≤ S) (hz₀ : T z ≠ 0),
      let J := extChartAt HS x
      let p := J.symm (euclideanTwoToComplex.symm (z + euclideanTwoToComplex (J x)))
      (F ⟨T z,hzS,hz₀⟩ : ℂ) = b p / ‖b p‖)
    (sign : ℤ) (hsign : (if 0 < (complexRealJacobian L).det then 1 else -1) = sign)
    {r : ℝ} (hr : 0 < r) (hrD : r < D.radius) {z : Circle} (γ : Path z z)
    (hγ : ∀ t : I, (γ t : ℂ) = b (surfaceIndexCircle x r t) / ‖b (surfaceIndexCircle x r t)‖) :
    sign * circleWinding γ < 0 := by
  obtain ⟨ε,hε,hεRead⟩ := exists_centeredChartLoop_degree_transport hR hρ hρS F T hT hT₀ hL hdet
  let s := min R (min ε D.radius) / 2
  have hs : 0 < s := half_pos (lt_min hR (lt_min hε D.radius_pos))
  have hsR : s < R := (half_lt_self (lt_min hR (lt_min hε D.radius_pos))).trans_le (min_le_left ..)
  have hsε : s < ε := (half_lt_self (lt_min hR (lt_min hε D.radius_pos))).trans_le
    ((min_le_right ..).trans (min_le_left ..))
  have hsD : s < D.radius := (half_lt_self (lt_min hR (lt_min hε D.radius_pos))).trans_le
    ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨w,hw,hw₀,hwS,z',η,hη,hwind⟩ := hεRead s hs hsε
  have hη' (t : I) :
      (η t : ℂ) =
      (let J := extChartAt HS x
       let G := fun v : ℂ => b (J.symm (euclideanTwoToComplex.symm v))
       let z₀ := euclideanTwoToComplex (J x)
       let v := s • (circleTurn 1 t : ℂ) + z₀
       G v / ‖G v‖) := by
    have ht : ‖s • (circleTurn 1 t : ℂ)‖ < R := by
      rw [norm_smul,Real.norm_of_nonneg hs.le,Circle.norm_coe,mul_one]
      exact hsR
    have hh := hRead (s • (circleTurn 1 t : ℂ)) ht
      (hw t ▸ hwS t) (hw t ▸ hw₀ t)
    have he : (η t : ℂ) = F ⟨w t,hwS t,hw₀ t⟩ :=
      congrArg (fun z : Circle => (z : ℂ)) (hη t)
    have hPair : (⟨w t,hwS t,hw₀ t⟩ : {z : ℂ | ‖z‖ ≤ S ∧ z ≠ 0}) =
        ⟨T (s • (circleTurn 1 t : ℂ)),hw t ▸ hwS t,hw t ▸ hw₀ t⟩ :=
      Subtype.ext (hw t)
    exact he.trans ((congrArg (fun u => (F u : ℂ)) hPair).trans hh)
  have hγ' (t : I) :
      (γ t : ℂ) =
      (let J := extChartAt HS x
       let G := fun v : ℂ => b (J.symm (euclideanTwoToComplex.symm v))
       let z₀ := euclideanTwoToComplex (J x)
       let v := circleMap z₀ r ((2 * Real.pi) * (t : ℝ) - Real.pi)
       G v / ‖G v‖) := hγ t
  rw [D.circleWinding_eq_of_centered_radius hD hb hiso hr hrD hs hsD γ η hγ' hη',hwind,← hsign]
  by_cases h : 0 < (complexRealJacobian L).det <;> simpa [h] using hNeg

end PLaplaceGenus

#print axioms PLaplaceGenus.preferredChart_signedWinding_lt_zero_of_referenceDirection
