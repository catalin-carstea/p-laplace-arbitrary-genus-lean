import WolffPreparedProfileGerms
import WolffIntrinsicAdaptedOrientation
import WolffIntrinsicNormalizedBackground
import Proof.WolffParametricAdaptedJacobian

noncomputable section

set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The profile gradient, conductivity and coframe entering the remainder
are the actual three fields at the point on the original inverse sheet. -/
theorem PreparedProfileData.remainder_intrinsic_reads
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {n : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V n)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : EqOn e κ e.source) (hKT : K ⊆ e.target) {z : E} (hz : z ∈ K) :
    let Φ := globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y))
    let u := ambientApproximateProfile h κ a V
    ContMDiff HS IE ∞ Φ →
    intrinsicNormalizedBackground h κ Φ u (e.symm z) =
      adaptedRelativeProfileCovector hp (Q.B.curry h) (Q.Θ.curry h)
        (Q.W.curry h) (fun j _ => chartAxis j) (h,z,z 1/h) ∧
    γ (e.symm z) = Q.Γ z ∧
    intrinsicAdaptedJacobian κ Φ (e.symm z) =
      parametricAdaptedJacobian hp Q.B Q.Θ (h,z,z 1/h) := by
  intro Φ u hΦ
  obtain ⟨hz', hu, hΦGerm⟩ := Q.physical_germs κ hκ.continuous he hKT h hz
  refine ⟨?_, (Q.weight_germ z hz).self_of_nhds.symm, ?_⟩
  · rw [intrinsicNormalizedBackground_eq_relativeProfile hp hh κ Φ u hImm
      (Q.B.curry h) (Q.Θ.curry h) (Q.W.curry h)
      (Q.smooth_W.comp (contDiff_const.prodMk contDiff_id))
      (hκ.mdifferentiableAt (by simp)) hΦGerm.self_of_nhds hu, hz']
  · have hDer := hasFDerivAt_parametricAdaptedJacobian hp hh.ne' Q.B Q.Θ Q.smooth_B Q.smooth_Θ (κ (e.symm z))
    rw [intrinsicAdaptedJacobian_eq_of_germ κ Φ hκ hImm hΦ _
      hDer.differentiableAt hΦGerm, hDer.fderiv, euclideanJacobian_matrixOperator, hz']

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.remainder_intrinsic_reads
