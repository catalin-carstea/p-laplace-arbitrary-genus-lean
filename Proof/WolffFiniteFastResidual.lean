import Proof.WolffFastResidualEstimate

noncomputable section

open Function Set
open scoped ContDiff BigOperators

namespace PLaplaceGenus.Wolff

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A finite family of compact developing windows uses one fast residual
bound through any fixed derivative order. The wavelength remains common
to all chart reads. -/
theorem exists_finite_fastResidual_scaledJetBound
    (f : ι → ℝ × (E × ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (Y : ι → E →L[ℝ] ℝ) (U K : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    {T : ℝ} (hT : 0 < T) (hper : ∀ i h q, Periodic (fun s => f i (h,q,s)) T)
    (N k : ℕ) (hzero : ∀ i q, q ∈ U i → ∀ s d,
      d ≤ N → iteratedDeriv d (fun h => f i (h,q,s)) 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ i d, d ≤ k → ∀ q ∈ K i,
      h^d * ‖iteratedFDeriv ℝ d ((fun x => f i (h,x)) ∘ fastPhaseGraph (Y i) h) q‖ ≤
        C * h^(N+1) := by
  classical
  have hB (j : ι × Fin (k+1)) :=
    exists_fastResidual_scaledJetBound (f j.1) (hf j.1) (Y j.1)
      (hU j.1) (hK j.1) (hKU j.1) hT (hper j.1) N j.2 (hzero j.1)
  choose D hD hBD using hB
  refine ⟨∑ j, D j, Finset.sum_nonneg fun j _ => hD j, ?_⟩
  intro h hh i d hd q hq
  let j : ι × Fin (k+1) := (i, ⟨d, Nat.lt_succ_iff.mpr hd⟩)
  exact (hBD j h hh q hq).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := D) (fun j _ => hD j) (Finset.mem_univ j))
    (pow_nonneg hh.1.le _))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_finite_fastResidual_scaledJetBound
