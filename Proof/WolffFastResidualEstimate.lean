import Proof.WolffFastEvaluation
import Proof.WolffLocalPartialTaylorBound

noncomputable section
open Function Set
open scoped ContDiff
namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluating at a fast linear phase retains the residual's order in
semiclassically scaled derivatives. -/
theorem exists_fastResidual_scaledJetBound (f : ℝ × (E × ℝ) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (Y : E →L[ℝ] ℝ)
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {T : ℝ} (hT : 0 < T) (hper : ∀ h q, Periodic (fun s => f (h,q,s)) T) (N k : ℕ)
    (hzero : ∀ q ∈ U, ∀ s i, i ≤ N → iteratedDeriv i (fun h => f (h,q,s)) 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ q ∈ K,
      h^k * ‖iteratedFDeriv ℝ k ((fun x => f (h,x)) ∘ fastPhaseGraph Y h) q‖ ≤ C * h^(N+1) := by
  obtain ⟨C,hC,hB⟩ := exists_uniform_periodic_partialTaylor_bound_on f hf hU hK hKU
    (b := 1) hT hper N k hzero
  refine ⟨(max 1 ‖Y‖)^k*C, by positivity,fun h hh q hq => ?_⟩
  have hs : ContDiff ℝ k (fun x => f (h,x)) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  apply (scaled_iteratedFDeriv_fastPhase_le Y hh.1 hh.2 hs q).trans
  have he : fastPhaseGraph Y h q = (q,h⁻¹ * Y q) := rfl
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB h ⟨hh.1.le,hh.2⟩ q hq _) (by positivity)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fastResidual_scaledJetBound
