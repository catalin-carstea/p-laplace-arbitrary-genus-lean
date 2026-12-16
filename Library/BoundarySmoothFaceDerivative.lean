import SurfaceBoundaryTangentialTrace
import SurfaceFlatInducedMetric

noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Read a C¹ surface function along the real face parameter using its
literal intrinsic chart boundary differential. -/
theorem hasDerivAt_actualBoundaryCurve_of_face
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (γ : ℝ → M) (y : ℝ → ℝ) {t s : ℝ}
    (hγ : ContinuousAt γ t) (hSrc : γ t ∈ c.source)
    (hy : y t ∈ c.innerBoundaryWindow) (hVel : HasDerivAt y (-s) t)
    (hRead : c.coordinates ∘ γ =ᶠ[𝓝 t] fun z => surfaceBoundaryLine (y z)) :
    HasDerivAt (f ∘ γ)
      (-s * surfaceChartCovector f c (chartProductCoordinates.symm (0,y t)) 1) t := by
  have hScalar := hasDerivAt_surfaceBoundaryValue c hc hf hy
  have hComp := hScalar.comp t hVel
  have hNear : (fun z => f (c.chart.symm (surfaceBoundaryModelPoint (y z)))) =ᶠ[𝓝 t] f ∘ γ := by
    filter_upwards [hγ.preimage_mem_nhds (c.isOpen_source.mem_nhds hSrc),hRead] with z hz he
    have hs : γ z ∈ c.coordinates.source := by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using c.source_subset hz
    have hInv : c.coordinates.symm (surfaceBoundaryLine (y z)) = γ z :=
      (congrArg c.coordinates.symm he.symm).trans (c.coordinates.left_inv hs)
    change f (c.chart.symm (surfaceBoundaryModelPoint (y z))) = f (γ z)
    rw [← hInv]
    exact congrArg (fun x => f (c.chart.symm x)) (((HS).left_inv (surfaceBoundaryModelPoint (y z))).symm)
  simpa only [Function.comp_apply,mul_comm] using hComp.congr_of_eventuallyEq hNear.symm

/-- The velocity of the actual developed boundary curve uses the
tangential column of the same intrinsic Jacobian as the flux. -/
theorem hasDerivAt_developedBoundaryCurve_of_face
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (γ : ℝ → M) (y : ℝ → ℝ) {t s : ℝ}
    (hγ : ContinuousAt γ t) (hSrc : γ t ∈ c.source)
    (hy : y t ∈ c.innerBoundaryWindow) (hVel : HasDerivAt y (-s) t)
    (hRead : c.coordinates ∘ γ =ᶠ[𝓝 t] fun z => surfaceBoundaryLine (y z)) :
    let P := surfaceDevelopingJacobian κ c (chartProductCoordinates.symm (0,y t))
    HasDerivAt (κ ∘ γ) ((-s) • WithLp.toLp 2 (P.col 1)) t := by
  intro P
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have hPi : HasDerivAt (fun z i => κ (γ z) i) (fun i => (-s) * P i 1) t := by
    apply hasDerivAt_pi.2
    intro i
    have hκi : ContMDiff HS IR 1 (fun z => κ z i) :=
      ((EuclideanSpace.proj i).contDiff.contMDiff.comp hκ).of_le (by simp)
    exact hasDerivAt_actualBoundaryCurve_of_face c hc _ hκi γ y hγ hSrc hy hVel hRead
  exact L.hasFDerivAt.comp_hasDerivAt t hPi

end PLaplaceGenus

#print axioms PLaplaceGenus.hasDerivAt_actualBoundaryCurve_of_face
#print axioms PLaplaceGenus.hasDerivAt_developedBoundaryCurve_of_face
