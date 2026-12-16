import FlatBoundaryGlue
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor fields on opposite closed sides of a flat cut glue smoothly when
their coefficients agree along the cut through the requested order. -/
theorem contDiffOn_flatGlue_of_taylor (ℓ : E →L[ℝ] ℝ) {S : Set E} (hS : IsClosed S)
    {n : ℕ} {fPos fNeg : E → F} {PPos PNeg : E → FormalMultilinearSeries ℝ E F}
    (hPos : HasFTaylorSeriesUpToOn n fPos PPos (flatPositive ℓ S))
    (hNeg : HasFTaylorSeriesUpToOn n fNeg PNeg (flatNegative ℓ S))
    (hmatch : ∀ x ∈ S, ℓ x = 0 → ∀ m : ℕ, m ≤ n → PPos x m = PNeg x m) :
    ContDiffOn ℝ n (fun x => if 0 ≤ ℓ x then fPos x else fNeg x) (interior S) := by
  let P (x : E) : FormalMultilinearSeries ℝ E F := if 0 ≤ ℓ x then PPos x else PNeg x
  have hPosEq (m : ℕ) : EqOn (P · m) (PPos · m) (flatPositive ℓ S) :=
    fun x hx => by
      have hx' : 0 ≤ ℓ x := hx.2
      exact congrArg (fun Q : FormalMultilinearSeries ℝ E F => Q m) (ite_eq_left hx')
  have hNegEq (m : ℕ) (hm : m ≤ n) : EqOn (P · m) (PNeg · m) (flatNegative ℓ S) := by
    intro x hx
    have hx' : ℓ x ≤ 0 := hx.2
    rcases hx'.lt_or_eq with hlt | he
    · simp [P, hlt.not_ge]
    · simpa [P, he] using hmatch x hx.1 he m hm
  have hPS : IsClosed (flatPositive ℓ S) := hS.inter (isClosed_le continuous_const ℓ.continuous)
  have hMS : IsClosed (flatNegative ℓ S) := hS.inter (isClosed_le ℓ.continuous continuous_const)
  have hsub : interior S ⊆ flatPositive ℓ S ∪ flatNegative ℓ S := by
    intro x hx
    rcases le_total 0 (ℓ x) with h | h
    · exact Or.inl ⟨interior_subset hx, h⟩
    · exact Or.inr ⟨interior_subset hx, h⟩
  have ht : HasFTaylorSeriesUpToOn (n : ℕ∞) (fun x => if 0 ≤ ℓ x then fPos x else fNeg x) P
      (interior S) := by
    constructor
    · intro x hx
      by_cases h : 0 ≤ ℓ x
      · simpa only [P, ite_eq_left h] using hPos.zero_eq x ⟨interior_subset hx, h⟩
      · simpa only [P, ite_eq_right h] using hNeg.zero_eq x ⟨interior_subset hx, (lt_of_not_ge h).le⟩
    · intro m hm x hx
      have hm' : m < n := by exact_mod_cast hm
      have hsucc : m.succ ≤ n := hm'
      have hp y (hy : y ∈ flatPositive ℓ (interior S)) :=
        (hPos.fderivWithin m (by exact_mod_cast hm') y ⟨interior_subset hy.1, hy.2⟩).mono
          (show flatPositive ℓ (interior S) ⊆ flatPositive ℓ S from fun _ hy' =>
            ⟨interior_subset hy'.1, hy'.2⟩)
      have hn y (hy : y ∈ flatNegative ℓ (interior S)) :=
        (hNeg.fderivWithin m (by exact_mod_cast hm') y ⟨interior_subset hy.1, hy.2⟩).mono
          (show flatNegative ℓ (interior S) ⊆ flatNegative ℓ S from fun _ hy' =>
            ⟨interior_subset hy'.1, hy'.2⟩)
      have h := hasFDerivAt_flatGlue ℓ isOpen_interior hp hn
        (fun y hy h0 => hmatch y (interior_subset hy) h0 m hm'.le)
        (fun y hy h0 => congrArg ContinuousMultilinearMap.curryLeft
          (hmatch y (interior_subset hy) h0 m.succ hsucc)) hx
      have hFun : (fun y => if 0 ≤ ℓ y then PPos y m else PNeg y m) = (P · m) := by
        funext y
        by_cases hy : 0 ≤ ℓ y <;> simp [P, hy]
      rw [hFun] at h
      by_cases hsign : 0 ≤ ℓ x <;>
        simpa [P, hsign] using h.hasFDerivWithinAt (s := interior S)
    · intro m hm
      have hm' : m ≤ n := by exact_mod_cast hm
      exact (((hPos.cont m (by exact_mod_cast hm')).congr (hPosEq m)).union_of_isClosed
        ((hNeg.cont m (by exact_mod_cast hm')).congr (hNegEq m hm')) hPS hMS).mono hsub
  exact ht.contDiffOn

#print axioms contDiffOn_flatGlue_of_taylor

end PLaplaceGenus
