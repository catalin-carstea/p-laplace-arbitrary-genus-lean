import WolffPreparedChartModel
import WolffOffCriticalCorrectedInputs
import Proof.WolffAdaptedChartMetric

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M P₀ : Type*} [TopologicalSpace M]

/-- The adapted metric and weighted flux matrix are smooth and positive
on the actual forcing window. -/
theorem PreparedProfileData.weighted_chart_metric
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P₀} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P₀ → ℝ}
    {V : ℝ × (ℝ × (P₀ × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (F : E ≃ₜ E) (hF : (F : E → E) =
      euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h))
    (hFS : ContDiff ℝ ∞ (F : E → E)) (hInvS : ContDiff ℝ ∞ (F.symm : E → E))
    (Ω : Opens E) (hD : ∀ z ∈ Ω, 0 < (fderiv ℝ (F : E → E) (F.symm z)).det) :
    let β := F.symm
    let X (z : E) := parametricAdaptedJacobian hp Q.B Q.Θ (h,β z,β z 1/h)
    let G (z : E) := (X z)⁻¹ᵀ * (X z)⁻¹
    let γ' := Q.Γ ∘ β
    ContDiffOn ℝ ∞ G Ω ∧ (∀ z ∈ Ω, (G z).PosDef) ∧
      ContDiffOn ℝ ∞ (fun z => weightedPChartMatrix p (γ' z) (G z)) Ω ∧
      ∀ z ∈ Ω, (weightedPChartMatrix p (γ' z) (G z)).PosDef := by
  intro β X G γ'
  have hX (z : E) : X z = euclideanJacobian (fderiv ℝ (F : E → E) (β z)) :=
    (Q.background_global_gradient hh F hF hInvS).2.2 z
  have hS (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z => X z i j) Ω := by
    have hEntry : (fun z : E => X z i j) =
        fun z => (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ (F : E → E) (β z) (chartAxis j)) := by
      funext z
      rw [hX z,euclideanJacobian_apply_axis]
      rw [chartAxis,EuclideanSpace.basisFun_apply]
      rfl
    rw [hEntry]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (((hFS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp hInvS)).contDiffOn
  have hNd (z : E) (hz : z ∈ Ω) : (X z).det ≠ 0 := by
    rw [hX z,euclideanJacobian,LinearMap.det_toMatrix]
    exact (hD z hz).ne'
  have hG : ContDiffOn ℝ ∞ G Ω :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 (contDiffOn_adaptedChartMetric X hS hNd i)
  have hGPos (z : E) (hz : z ∈ Ω) : (G z).PosDef := adaptedChartMetric_posDef (hNd z hz)
  exact ⟨hG,hGPos,correctedWeightedPChartMatrix_smooth_posDef
    (Q.smooth_Γ.comp hInvS).contDiffOn (fun z _ => Q.positive_Γ (β z)) hG hGPos⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.weighted_chart_metric
