import Proof.WolffFastEvaluation
import Proof.WolffPartialTaylorBound

noncomputable section

open Function Set
open scoped ContDiff BigOperators

namespace PLaplaceGenus.Wolff

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Finite periodic families of smooth joint coefficients have uniformly
bounded semiclassical jets after fast evaluation. -/
theorem exists_uniform_fastCoefficient_scaledJetBound
    (f : ι → ℝ × (E × ℝ) → F) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (Y : ι → E →L[ℝ] ℝ) (K : ι → Set E) (hK : ∀ i, IsCompact (K i))
    {T : ℝ} (hT : 0 < T) (hper : ∀ i h q, Periodic (fun s => f i (h,q,s)) T)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ i d, d ≤ k → ∀ q ∈ K i,
      h^d * ‖iteratedFDeriv ℝ d ((fun x => f i (h,x)) ∘ fastPhaseGraph (Y i) h) q‖ ≤ C := by
  classical
  have he (j : ι × Fin (k+1)) := exists_uniform_periodic_partial_jet_bound
    (f j.1) (hf j.1) (hK j.1) (b := 1) hT (hper j.1) j.2
  choose D hD hBD using he
  let b (j : ι × Fin (k+1)) := (max 1 ‖Y j.1‖)^j.2.val * D j
  have hb (j : ι × Fin (k+1)) : 0 ≤ b j :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left ..)) _) (hD j)
  refine ⟨∑ j, b j, Finset.sum_nonneg fun j _ => hb j, ?_⟩
  intro h hh i d hd q hq
  let j : ι × Fin (k+1) := (i,⟨d,Nat.lt_succ_iff.mpr hd⟩)
  have hs : ContDiff ℝ d (fun x => f i (h,x)) :=
    ((hf i).comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  apply (scaled_iteratedFDeriv_fastPhase_le (Y i) hh.1 hh.2 hs q).trans
  have hread : fastPhaseGraph (Y i) h q = (q,h⁻¹ * Y i q) := rfl
  rw [hread]
  refine (show _ ≤ b j from mul_le_mul_of_nonneg_left
    (hBD j h ⟨hh.1.le,hh.2⟩ q hq _) (by positivity)).trans ?_
  exact Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ j)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_fastCoefficient_scaledJetBound
