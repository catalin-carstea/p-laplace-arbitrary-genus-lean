import WolffPreparedProfileData
import WolffAmbientApproximateProfile
import WolffGlobalModulatedDeveloping

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M P : Type*} [TopologicalSpace M]

/-- At each protected point, the chart profiles and modulation are
germs of the same actual ambient scalar and adapted coordinates. -/
theorem PreparedProfileData.physical_germs
    {p : ℝ} {hp : 1 < p} {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (κ : M → E) (hκ : Continuous κ) (he : EqOn e κ e.source)
    (hKT : K ⊆ e.target) (h : ℝ) {q : E} (hq : q ∈ K) :
    let x := e.symm q
    let Φ := globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y))
    let u := ambientApproximateProfile h κ a V
    κ x = q ∧
      (u =ᶠ[𝓝 x] wolffDevelopedProfileFunction h (Q.W.curry h) ∘ κ) ∧
      (Φ =ᶠ[𝓝 x] euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h) ∘ κ) := by
  intro x Φ u
  have hqT : q ∈ e.target := hKT hq
  have hx : x ∈ e.source := e.map_target hqT
  have hCoord : κ x = q := (he hx).symm.trans (e.right_inv hqT)
  refine ⟨hCoord,?_,?_⟩
  · apply ambientApproximateProfile_eq_local κ a V Q.W e he hκ hx
    rw [hCoord]
    exact Q.profile_germ (h,h,q,q 1/h) hq
  · obtain ⟨hB,hΘ⟩ := Q.slow_germs (h,q) hq
    have hPair : Continuous (fun y : M => (h,κ y)) :=
      (continuous_const : Continuous (fun _ : M => h)).prodMk hκ
    have hArg : Tendsto (fun y : M => (h,κ y)) (𝓝 x) (𝓝 (h,q)) := by
      rw [← hCoord]
      exact hPair.continuousAt (x := x)
    filter_upwards [hArg.eventually hB,hArg.eventually hΘ,e.open_source.mem_nhds hx]
      with y hyb hyθ hy
    have hyInv : e.symm (κ y) = y := by rw [← he hy,e.left_inv hy]
    change Q.B (h,κ y) = b (h,a (e.symm (κ y))) at hyb
    change Q.Θ (h,κ y) = θ (h,a (e.symm (κ y))) at hyθ
    rw [hyInv] at hyb hyθ
    simp only [Φ,globalModulatedDeveloping,euclideanModulatedAdaptation,Function.comp_apply,
      Function.curry,hyb,hyθ]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.physical_germs
