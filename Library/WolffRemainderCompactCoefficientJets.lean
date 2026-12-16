import WolffRemainderPhysicalJets
import WolffSmoothChartExtension

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Extend only after estimating the exact local coefficients. The
extension preserves all exact readings and scaled bounds on the cover
because it agrees with the local coefficient near each protected point. -/
theorem exists_rescaledCoefficientJets_of_local_scaled_bounds
    {Ω : Opens E} {h : ℝ} {ι : Type*} [Fintype ι]
    (Q : WolffAffineRemainderCover Ω h ι) (hh : 0 ≤ h)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hΩK : (Ω : Set E) ⊆ K)
    {c P G : (Fin 2 × Fin 2) → E → ℝ} {q : E → ℝ} {H : ℝ}
    (hc : ∀ a, ContDiffOn ℝ ∞ (c a) U) (hP : ∀ a, ContDiffOn ℝ ∞ (P a) U)
    (hG : ∀ a, ContDiffOn ℝ ∞ (G a) U) (hq : ContDiffOn ℝ ∞ q U)
    (hc' : ∀ a n, n ≤ 3 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n (c a) x‖ ≤ H)
    (hP' : ∀ a n, n ≤ 3 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n (P a) x‖ ≤ H)
    (hG' : ∀ a n, n ≤ 3 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n (G a) x‖ ≤ H)
    (hq' : ∀ n, n ≤ 2 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n q x‖ ≤ H) :
    ∃ (c₀ P₀ G₀ : (Fin 2 × Fin 2) → E → ℝ) (q₀ : E → ℝ),
      (∀ a x, x ∈ K → c₀ a =ᶠ[𝓝 x] c a) ∧
      (∀ a x, x ∈ K → P₀ a =ᶠ[𝓝 x] P a) ∧
      (∀ a x, x ∈ K → G₀ a =ᶠ[𝓝 x] G a) ∧
      (∀ x ∈ K, q₀ =ᶠ[𝓝 x] q) ∧ WolffRescaledCoefficientJets Q c₀ P₀ G₀ q₀ H := by
  have extend {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
      ∃ f₀ : E → ℝ, ContDiff ℝ ∞ f₀ ∧ ∀ x ∈ K, f₀ =ᶠ[𝓝 x] f := by
    obtain ⟨f₀,hs,_,_,he⟩ := exists_contDiff_compactSupport_eq_near_compact hK hU hKU hf
    exact ⟨f₀,hs,he⟩
  choose c₀ hc₀ hce using fun a => extend (hc a)
  choose P₀ hP₀ hPe using fun a => extend (hP a)
  choose G₀ hG₀ hGe using fun a => extend (hG a)
  obtain ⟨q₀,hq₀,hqe⟩ := extend hq
  have jet {f f₀ : E → ℝ} (he : ∀ x ∈ K, f₀ =ᶠ[𝓝 x] f)
      {n : ℕ} {x : E} (hx : x ∈ Ω) :
      iteratedFDeriv ℝ n f₀ x = iteratedFDeriv ℝ n f x :=
    ((he x (hΩK hx)).iteratedFDeriv ℝ n).eq_of_nhds
  refine ⟨c₀,P₀,G₀,q₀,hce,hPe,hGe,hqe,
    WolffRescaledCoefficientJets.of_physical_scaled_bounds Q hh hc₀ hP₀ hG₀ hq₀ ?_ ?_ ?_ ?_⟩
  · intro a n hn x hx
    rw [jet (hce a) hx]
    exact hc' a n hn x hx
  · intro a n hn x hx
    rw [jet (hPe a) hx]
    exact hP' a n hn x hx
  · intro a n hn x hx
    rw [jet (hGe a) hx]
    exact hG' a n hn x hx
  · intro n hn x hx
    rw [jet hqe hx]
    exact hq' n hn x hx

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_rescaledCoefficientJets_of_local_scaled_bounds
