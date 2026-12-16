import Proof.WolffActualRadialFluxAgreement
import WolffPreparedProfileData

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M ι P : Type*} [TopologicalSpace M] [Fintype ι]

/-- The flux used in the recursion agrees with the original radial
flux at the actual unadapted profile covector of each prepared sheet. -/
theorem eventually_preparedProfile_radialFluxRead
    {p : ℝ} {hp : 1 < p} {e : ι → OpenPartialHomeomorph M E} {K : ι → Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N)
    (hK : ∀ i, IsCompact (K i))
    (hJ : ∀ q s, J =ᶠ[𝓝 (Real.exp (b (0,q)) • fastProfileVector hp (s+θ (0,q)))] radialPFlux p) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i q, q ∈ K i →
      J =ᶠ[𝓝 (wolffDevelopedProfileCovector h ((Q i).W.curry h) (wolffDevelopedFastGraph h q))]
        radialPFlux p := by
  apply Filter.eventually_all.mpr
  intro i
  have hNear (q : E) (hq : q ∈ K i) (s : ℝ) :
      J =ᶠ[𝓝 (Real.exp ((Q i).B (0,q)) • fastProfileVector hp (s+(Q i).Θ (0,q)))] radialPFlux p := by
    obtain ⟨hb,hθ⟩ := (Q i).slow_germs (0,q) hq
    rw [hb.self_of_nhds,hθ.self_of_nhds]
    exact hJ (a ((e i).symm q)) s
  have hData := eventually_radialFlux_eq_near_diagonalProfileCovector hp J
    ((Q i).B.curry 0) ((Q i).Θ.curry 0) wolffDevelopedProfileDirection
    (fun _ => contDiff_const) (fun _ => rfl) (fun _ _ _ => rfl) (Q i).W (Q i).smooth_W
    ((Q i).leading 0) (Q i).periodic (hK i) hNear
  filter_upwards [hData] with h hh
  intro q hq
  rw [wolffDevelopedFastGraph_apply]
  exact hh q hq (q 1/h)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.eventually_preparedProfile_radialFluxRead
