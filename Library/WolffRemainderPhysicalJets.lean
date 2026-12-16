import WolffRemainderFiniteModelMultipliers
import WolffClassicalAffineJets

noncomputable section
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Semiclassical derivative bounds for the physical coefficient functions
yield the multiplier jet bounds on every rescaled patch. -/
theorem WolffRescaledCoefficientJets.of_physical_scaled_bounds
    {Ω : Opens E} {h : ℝ} {ι : Type*} [Fintype ι]
    (Q : WolffAffineRemainderCover Ω h ι) (hh : 0 ≤ h)
    {c P G : (Fin 2 × Fin 2) → E → ℝ} {q : E → ℝ} {H : ℝ}
    (hc : ∀ a, ContDiff ℝ ∞ (c a)) (hP : ∀ a, ContDiff ℝ ∞ (P a))
    (hG : ∀ a, ContDiff ℝ ∞ (G a)) (hq : ContDiff ℝ ∞ q)
    (hc' : ∀ a n, n ≤ 3 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n (c a) x‖ ≤ H)
    (hP' : ∀ a n, n ≤ 3 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n (P a) x‖ ≤ H)
    (hG' : ∀ a n, n ≤ 3 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n (G a) x‖ ≤ H)
    (hq' : ∀ n, n ≤ 2 → ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n q x‖ ≤ H) :
    WolffRescaledCoefficientJets Q c P G q H := by
  have hread {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : ι) (n : ℕ)
      (hbound : ∀ x ∈ Ω, h ^ n * ‖iteratedFDeriv ℝ n f x‖ ≤ H)
      (x : E) (hx : x ∈ Q.rescaled i) :
      ‖iteratedFDeriv ℝ n (f ∘ affineDilation (Q.center i) h) x‖ ≤ H := by
    rw [norm_iteratedFDeriv_comp_affineDilation_on isOpen_univ hf.contDiffOn
      (Q.center i) h hh n (Set.mem_univ _)]
    have himage : affineDilation (Q.center i) h x ∈ Q.phys i := by
      change affineDilation (Q.center i) h x ∈ (Q.phys i : Set E)
      rw [← Q.image i]
      exact Set.mem_image_of_mem (affineDilation (Q.center i) h) hx
    exact hbound _ (Q.phys_le i himage)
  exact ⟨fun i a => (hc a).comp (contDiff_affineDilation (Q.center i) h),
    fun i a => (hP a).comp (contDiff_affineDilation (Q.center i) h),
    fun i a => (hG a).comp (contDiff_affineDilation (Q.center i) h),
    fun i => hq.comp (contDiff_affineDilation (Q.center i) h),
    fun i a n hn => hread (hc a) i n (hc' a n hn),
    fun i a n hn => hread (hP a) i n (hP' a n hn),
    fun i a n hn => hread (hG a) i n (hG' a n hn),
    fun i n hn => hread hq i n (hq' n hn)⟩

#print axioms WolffRescaledCoefficientJets.of_physical_scaled_bounds
end PLaplaceGenus.Wolff
