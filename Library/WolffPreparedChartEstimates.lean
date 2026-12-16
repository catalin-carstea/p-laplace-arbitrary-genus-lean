import WolffPreparedProfileData
import Proof.WolffParametricPrincipalThreeJets
import Proof.WolffAdaptedLogCovector

noncomputable section

open Function Matrix Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "Axis" => EuclideanSpace.single (𝕜 := ℝ)

variable {M P : Type*} [TopologicalSpace M]

/-- The annulus, principal jets and logarithmic covector of a prepared
profile are controlled together on the same moving sheet. -/
theorem PreparedProfileData.exists_chart_coefficient_bounds
    {p : ℝ} {hp : 1 < p} {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N) (hK : IsCompact K)
    (β : ℝ → E → E) (S : ℝ → Set E) {ε A : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ 3 (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h) x‖ ≤ A) :
    let B (h : ℝ) := modulatedPrincipalCoefficient hp (Q.B.curry h) (Q.Θ.curry h)
      (Q.W.curry h) (fun i _ => chartAxis i) h (β h)
    let ℓ (h : ℝ) (i : Fin 2) := fun x => fderiv ℝ ((Real.log ∘ Q.Γ) ∘ β h) x (chartAxis i)
    ∃ η C D : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ C ∧ 0 ≤ D ∧
      (∀ h ∈ Ioc (0 : ℝ) η, ∀ q ∈ K,
        (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp (Q.B.curry h) (Q.Θ.curry h)
          (Q.W.curry h) (fun i _ => chartAxis i) (h,q,q 1/h)‖) ∧
      (∀ h ∈ Ioc (0 : ℝ) η, ∀ i j x, x ∈ S h → ∀ n ≤ 3,
        h^n * ‖iteratedFDeriv ℝ n (fun y => B h y i j - (1 : Mat₂) i j) x‖ ≤ C*h) ∧
      (∀ h ∈ Ioc (0 : ℝ) η, ∀ x ∈ S h, ∀ i,
        |ℓ h i x| ≤ D ∧ ∀ k : Fin 2, |h * fderiv ℝ (ℓ h i) x (Axis k 1)| ≤ D) := by
  intro B ℓ
  have hL : ContDiff ℝ ∞ (Real.log ∘ Q.Γ) := Q.smooth_Γ.log (fun x => (Q.positive_Γ x).ne')
  obtain ⟨r,hr,_,_,_,_,hRead,hAnn⟩ := exists_parametric_relativeProfileRead hp
    Q.B Q.Θ Q.W (fun i _ => chartAxis i) Q.smooth_B Q.smooth_Θ Q.smooth_W
    (fun _ => contDiff_const) Q.leading Q.periodic hK
  obtain ⟨s,hs,hsε,C,hC,hJets⟩ := exists_parametricPrincipal_scaledThreeJetBound hp
    Q.B Q.Θ Q.W (fun i _ => chartAxis i) Q.smooth_B Q.smooth_Θ Q.smooth_W
    (fun _ => contDiff_const) Q.leading Q.periodic hK β S hε hε₁ hA hS hβ
  obtain ⟨D,hD,hLog⟩ := exists_adaptedLogCovector_bounds (Real.log ∘ Q.Γ) hL hK β S hε₁ hA hS
    (fun h hh => ⟨(hβ h hh).1,(hβ h hh).2.1,fun x hx =>
      ⟨((hβ h hh).2.2 x hx).1,((hβ h hh).2.2 x hx).2.1⟩⟩)
  let η := min r s
  have hηε : η ≤ ε := (min_le_right ..).trans hsε
  refine ⟨η,C,D,lt_min hr hs,hηε,hC,hD,?_,?_,?_⟩
  · intro h hh q hq
    rw [← hRead]
    exact (hAnn h ⟨hh.1.le,hh.2.trans (min_le_left ..)⟩ q hq (q 1/h)).1
  · intro h hh
    exact hJets h ⟨hh.1,hh.2.trans (min_le_right ..)⟩
  · intro h hh
    simpa only [ℓ,chartAxis,EuclideanSpace.basisFun_apply] using
      hLog h ⟨hh.1,hh.2.trans hηε⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.exists_chart_coefficient_bounds
