import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section

open Set Function Fin
open scoped ContDiff

namespace PLaplaceGenus.Wolff

/-- The single-block partition indexes the unique top-order term of
the iterated nonlinear chain rule. -/
def singleBlockPartition (n : ℕ) (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := by intro i _ j _ hij; exact (hij (Subsingleton.elim i j)).elim
  cover x := ⟨0, x, rfl⟩

theorem orderedFinpartition_eq_singleBlock_of_length_eq_one
    {n : ℕ} (hn : 0 < n) (c : OrderedFinpartition n) (hc : c.length = 1) :
    c = singleBlockPartition n hn := by
  classical
  rcases c with ⟨length, partSize, partSize_pos, emb, emb_strictMono, parts_strictMono, disj, cov⟩
  change length = 1 at hc
  subst length
  have hSize : partSize 0 = n := by
    let D : OrderedFinpartition n :=
      ⟨1, partSize, partSize_pos, emb, emb_strictMono, parts_strictMono, disj, cov⟩
    have h := Fintype.card_congr D.equivSigma
    simpa only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_one, D] using h
  have hh : partSize = fun _ => n := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact hSize
  subst partSize
  have he (i : Fin 1) : emb i = id := (emb_strictMono i).eq_id
  obtain rfl : emb = fun _ => id := funext he
  rfl

/-- All parts in any remaining partition have strictly lower order. -/
theorem orderedFinpartition_partSize_lt_of_ne_singleBlock
    {n : ℕ} (hn : 0 < n) (c : OrderedFinpartition n)
    (hc : c ≠ singleBlockPartition n hn) (i : Fin c.length) : c.partSize i < n := by
  classical
  have hLength : 1 < c.length := by
    have hPos := c.length_pos hn
    by_contra h
    exact hc (orderedFinpartition_eq_singleBlock_of_length_eq_one hn c (by omega))
  have hCard : (∑ j, c.partSize j) = n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hj : ∃ j : Fin c.length, j ≠ i := by
    by_cases hi : i = ⟨0, c.length_pos hn⟩
    · refine ⟨⟨1, hLength⟩, ?_⟩
      rw [hi]
      exact fun he => (show (1 : ℕ) ≠ 0 from by decide) (congrArg Fin.val he)
    · exact ⟨⟨0, c.length_pos hn⟩, Ne.symm hi⟩
  obtain ⟨j, hij⟩ := hj
  have hBound : c.partSize i + c.partSize j ≤ ∑ k, c.partSize k := by
    rw [← Finset.sum_pair (Ne.symm hij)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hJ := c.partSize_pos j
  omega

#print axioms orderedFinpartition_eq_singleBlock_of_length_eq_one
#print axioms orderedFinpartition_partSize_lt_of_ne_singleBlock
end PLaplaceGenus.Wolff
