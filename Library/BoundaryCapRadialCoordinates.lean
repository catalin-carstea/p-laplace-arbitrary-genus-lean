import DiskAttachmentCharts
import SurfaceMorseTrueCovectorWinding

noncomputable section

open Set Metric Function TauCeti Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus

/-- Continuous radial projection from the plane to the closed unit disk. -/
def capDiskProjection (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max ‖z‖ 1)⁻¹ • z, by
    have h : 0 < max ‖z‖ (1 : ℝ) := zero_lt_one.trans_le (le_max_right _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
    exact (inv_mul_le_iff₀ h).mpr (by simp)⟩

theorem continuous_capDiskProjection : Continuous capDiskProjection := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.max continuous_const).inv₀
    (fun z => (zero_lt_one.trans_le (le_max_right ‖z‖ (1 : ℝ))).ne')).smul continuous_id

theorem coe_capDiskProjection (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (capDiskProjection z : ℂ) = z := by
  simp [capDiskProjection, max_eq_right hz]

/-- The angular coordinate. Its value at the origin is immaterial. -/
def capDirection (z : ℂ) : Circle :=
  if h : z = 0 then 1 else Circle.homeomorphSphere.symm (homeomorphUnitSphereProd ℂ ⟨z,h⟩).1

theorem coe_capDirection {z : ℂ} (hz : z ≠ 0) :
    (capDirection z : ℂ) = ‖z‖⁻¹ • z := by
  simp [capDirection,hz]

theorem capDirection_circle (u : Circle) : capDirection (u : ℂ) = u := by
  apply Subtype.ext
  rw [coe_capDirection u.coe_ne_zero, Circle.norm_coe, inv_one, one_smul]

theorem continuousOn_capDirection : ContinuousOn capDirection ({0}ᶜ : Set ℂ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : ({0}ᶜ : Set ℂ) => capDirection x.val)
  convert Circle.homeomorphSphere.symm.continuous.comp
    (continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous) using 1
  funext x
  exact dite_eq_right (show x.val ≠ 0 from x.property)

theorem capDirection_norm_injective {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (ha : capDirection z = capDirection w) (hr : ‖z‖ = ‖w‖) : z = w := by
  have h := congrArg (fun u : Circle => (u : ℂ)) ha
  rw [coe_capDirection hz, coe_capDirection hw, hr] at h
  exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.mpr hw)) h

end PLaplaceGenus

#print axioms PLaplaceGenus.continuous_capDiskProjection
#print axioms PLaplaceGenus.continuousOn_capDirection
#print axioms PLaplaceGenus.capDirection_norm_injective
