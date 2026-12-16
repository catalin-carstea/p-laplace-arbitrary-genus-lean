import WolffDiscRemainderRead
import WolffRemainderCompactCoefficientJets

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local notation "Mat" => (Fin 2 × Fin 2)

/-- Full-disc cover and coefficient representatives of an actual developing
chart, with the wavelength-scaled bounds used in the local remainder theorem. -/
structure FullDiscRemainderChartData (H A : ℝ) (N : ℕ) {U : Opens E} {h : ℝ}
    (β : Type*) [Fintype β] (a : E → E) (c P G : Mat → E → ℝ) (q : E → ℝ) where
  cover : WolffAffineRemainderCover U h β
  shape : ∀ i, cover.rescaled i = discHalfDiscModel 0 2 false
  overlap_le : cover.overlap ≤ N
  background : E → E
  frame : Mat → E → ℝ
  transpose : Mat → E → ℝ
  weight : Mat → E → ℝ
  normalize : E → ℝ
  jets : WolffRescaledCoefficientJets cover frame transpose weight normalize H
  radial : ∀ i, ChartRadialBackground (cover.rescaled i)
    (background ∘ affineDilation (cover.center i) h) A
  background_read : background =ᵐ[(Vol).restrict U] a
  frame_read : ∀ k, frame k =ᵐ[(Vol).restrict U] c k
  transpose_read : ∀ k, transpose k =ᵐ[(Vol).restrict U] P k
  weight_read : ∀ k, weight k =ᵐ[(Vol).restrict U] G k
  normalize_read : normalize =ᵐ[(Vol).restrict U] q

/-- Give the exact physical reads on the working window by extending only
after the local scaled derivative estimates have been established. -/
theorem exists_fullDiscRemainderChartData_of_local_bounds
    {U : Opens E} {h A H : ℝ} (hh : 0 < h) {N : ℕ} {β : Type*} [Fintype β]
    (Q : WolffAffineRemainderCover U h β)
    (hShape : ∀ i, Q.rescaled i = discHalfDiscModel 0 2 false) (hOverlap : Q.overlap ≤ N)
    {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hUK : (U : Set E) ⊆ K)
    (a a₀ : E → E) (c P G c₀ P₀ G₀ : Mat → E → ℝ) (q q₀ : E → ℝ)
    (ha : EqOn a₀ a U) (hc : ∀ k, EqOn (c₀ k) (c k) U)
    (hP : ∀ k, EqOn (P₀ k) (P k) U) (hG : ∀ k, EqOn (G₀ k) (G k) U)
    (hq : EqOn q₀ q U)
    (hRad : ∀ i, ChartRadialBackground (Q.rescaled i) (a₀ ∘ affineDilation (Q.center i) h) A)
    (hcS : ∀ k, ContDiffOn ℝ ∞ (c₀ k) V) (hPS : ∀ k, ContDiffOn ℝ ∞ (P₀ k) V)
    (hGS : ∀ k, ContDiffOn ℝ ∞ (G₀ k) V) (hqS : ContDiffOn ℝ ∞ q₀ V)
    (hcJ : ∀ k n, n ≤ 3 → ∀ x ∈ U, h ^ n * ‖iteratedFDeriv ℝ n (c₀ k) x‖ ≤ H)
    (hPJ : ∀ k n, n ≤ 3 → ∀ x ∈ U, h ^ n * ‖iteratedFDeriv ℝ n (P₀ k) x‖ ≤ H)
    (hGJ : ∀ k n, n ≤ 3 → ∀ x ∈ U, h ^ n * ‖iteratedFDeriv ℝ n (G₀ k) x‖ ≤ H)
    (hqJ : ∀ n, n ≤ 2 → ∀ x ∈ U, h ^ n * ‖iteratedFDeriv ℝ n q₀ x‖ ≤ H) :
    Nonempty (FullDiscRemainderChartData (U := U) (h := h) H A N β a c P G q) := by
  obtain ⟨c₁, P₁, G₁, q₁, hc₁, hP₁, hG₁, hq₁, hJets⟩ :=
    exists_rescaledCoefficientJets_of_local_scaled_bounds Q hh.le hK hV hKV hUK
      hcS hPS hGS hqS hcJ hPJ hGJ hqJ
  have hMem := ae_restrict_mem (μ := Vol) U.isOpen.measurableSet
  refine ⟨⟨Q, hShape, hOverlap, a₀, c₁, P₁, G₁, q₁, hJets, hRad,
    (hMem.mono fun x hx => ha hx), fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩⟩
  · exact hMem.mono fun x hx => ((hc₁ k x (hUK hx)).eq_of_nhds).trans (hc k hx)
  · exact hMem.mono fun x hx => ((hP₁ k x (hUK hx)).eq_of_nhds).trans (hP k hx)
  · exact hMem.mono fun x hx => ((hG₁ k x (hUK hx)).eq_of_nhds).trans (hG k hx)
  · exact hMem.mono fun x hx => ((hq₁ x (hUK hx)).eq_of_nhds).trans (hq hx)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fullDiscRemainderChartData_of_local_bounds
