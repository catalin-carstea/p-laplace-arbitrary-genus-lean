import WolffPreparedProfileData
import Proof.WolffAdaptedChartMetric
import Proof.WolffParametricAdaptedJacobian

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

variable {M S : Type*} [TopologicalSpace M]

/-- On the original closed moving window the inverse read lies in the
prepared core, the normalized background stays in the annulus, and
the coframe transpose has the same bound as the forward derivative. -/
theorem PreparedProfileData.closed_coframe_bound
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → S} {γ : M → ℝ} {J : E → E} {b θ : ℝ × S → ℝ}
    {V : ℝ × (ℝ × (S × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (F : E ≃ₜ E) (hF : (F : E → E) =
      euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h))
    (O : Set E) (hO : O ⊆ F '' K) (hK : IsCompact K) {C : ℝ}
    (hForward : ∀ q ∈ K, ‖iteratedFDeriv ℝ 1 (F : E → E) q‖ ≤ C)
    (hAnn : ∀ q ∈ K, (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp (Q.B.curry h)
      (Q.Θ.curry h) (Q.W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖) :
    ∀ x ∈ closure O,
      let q := F.symm x
      let X := parametricAdaptedJacobian hp Q.B Q.Θ (h,q,q 1/h)
      q ∈ K ∧ ‖matrixOperator Xᵀ‖ ≤ C ∧
        (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp (Q.B.curry h)
          (Q.Θ.curry h) (Q.W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖ := by
  intro x hx q X
  have hx' : x ∈ F '' K := closure_minimal hO (hK.image F.continuous).isClosed hx
  have hq : q ∈ K := by
    obtain ⟨z,hz,rfl⟩ := hx'
    change F.symm (F z) ∈ K
    rwa [F.symm_apply_apply]
  have hD : fderiv ℝ (F : E → E) q = matrixOperator X := by
    rw [hF]
    exact (hasFDerivAt_parametricAdaptedJacobian hp hh.ne' Q.B Q.Θ Q.smooth_B Q.smooth_Θ q).fderiv
  refine ⟨hq,?_,hAnn q hq⟩
  rw [norm_matrixOperator_transpose,← hD,← norm_iteratedFDeriv_one]
  exact hForward q hq

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.closed_coframe_bound
