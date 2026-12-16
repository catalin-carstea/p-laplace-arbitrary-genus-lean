import WolffPreparedChartModel
import WolffPreparedClosedCoframe

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

/-- The closed-window gradient identity for the same model used in the
physical equation. The lower background bound and the transpose bound hold
on the closure needed for the corrected representative. -/
theorem PreparedProfileData.protected_background_read
    {M P : Type*} [TopologicalSpace M]
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (F : E ≃ₜ E) (hF : (F : E → E) =
      euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h))
    (hInv : ContDiff ℝ ∞ (F.symm : E → E))
    (O : Set E) (hO : O ⊆ F '' K) (hK : IsCompact K) {C : ℝ}
    (hForward : ∀ q ∈ K, ‖iteratedFDeriv ℝ 1 (F : E → E) q‖ ≤ C)
    (hAnn : ∀ q ∈ K, (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp (Q.B.curry h)
      (Q.Θ.curry h) (Q.W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖) :
    let v₀ := wolffDevelopedProfileFunction h (Q.W.curry h) ∘ F.symm
    let X (z : E) := parametricAdaptedJacobian hp Q.B Q.Θ (h,F.symm z,F.symm z 1/h)
    let α (z : E) := adaptedRelativeProfileCovector hp (Q.B.curry h)
      (Q.Θ.curry h) (Q.W.curry h) (fun j _ => chartAxis j) (h,F.symm z,F.symm z 1/h)
    ContDiff ℝ ∞ v₀ ∧ ∀ z ∈ closure O,
      (h * Real.exp (-(z 0 / h))) • matrixOperator (X z)ᵀ (gradient v₀ z) = α z ∧
      (1/2 : ℝ) ≤ ‖α z‖ ∧ ‖matrixOperator (X z)ᵀ‖ ≤ C := by
  intro v₀ X α
  have hGrad := Q.background_global_gradient hh F hF hInv
  have hBounds := Q.closed_coframe_bound hh F hF O hO hK hForward hAnn
  refine ⟨hGrad.1,fun z hz => ?_⟩
  exact ⟨(hGrad.2.1 z).symm,(hBounds z hz).2.2,(hBounds z hz).2.1⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.protected_background_read
