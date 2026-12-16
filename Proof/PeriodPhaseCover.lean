import Proof.LocalizedPeriodPhase
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section

open Set
open scoped BigOperators Topology

namespace PLaplaceGenus

/-- Disjoint open arcs admit one phase carrying all their local ray
conditions at once, with positive amplitude cutoffs on smaller arcs. -/
theorem exists_period_phase_cover
    {K A : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] [Fintype A]
    (D : A → C(K, ℂ)) (U : A → Set K) (hU : ∀ k, IsOpen (U k))
    (hdisj : Pairwise (fun k l => Disjoint (U k) (U l)))
    (x₀ : A → K) (hx : ∀ k, x₀ k ∈ U k) (hD : ∀ k, D k (x₀ k) ≠ 0)
    (β : A → ℝ) :
    ∃ (θ : C(K, ℝ)) (ρ : A → C(K, ℝ)),
      (∀ k x, 0 ≤ ρ k x) ∧ (∀ k, 0 < ρ k (x₀ k)) ∧
      (∀ k, EqOn (ρ k) 0 (U k)ᶜ) ∧
      ∀ k x, ρ k x ≠ 0 → D k x * Complex.exp ((θ x : ℂ) * Complex.I) =
        (‖D k x‖ : ℂ) * Complex.exp ((β k : ℂ) * Complex.I) := by
  classical
  have hPhase (k : A) := exists_localized_period_phase (D k) (hU k) (hx k) (hD k) (β k)
  choose W ψ hW hxW hsub hψ hread using hPhase
  have hCut (k : A) := exists_continuous_zero_one_of_isClosed (hW k).isClosed_compl
    (isClosed_singleton (x := x₀ k))
    (disjoint_left.mpr fun x hx' h1 => hx' ((mem_singleton_iff.mp h1).symm ▸ hxW k))
  choose ρ hρ₀ hρ₁ hρ using hCut
  let θ : C(K, ℝ) := ∑ k, ψ k
  have hWU (k : A) : W k ⊆ U k := subset_closure.trans (hsub k)
  refine ⟨θ,ρ,fun k x => (hρ k x).1,?_,?_,?_⟩
  · intro k
    rw [show ρ k (x₀ k) = 1 from hρ₁ k (mem_singleton _)]
    exact zero_lt_one
  · exact fun k x hx' => hρ₀ k (fun hxW' => hx' (hWU k hxW'))
  · intro k x hρx
    have hx' : x ∈ W k := by
      by_contra hn
      exact hρx (hρ₀ k hn)
    have hθ : θ x = ψ k x := by
      change (∑ l, ψ l) x = _
      rw [ContinuousMap.sum_apply, Finset.sum_eq_single k]
      · intro l _ hl
        exact hψ l (fun hxU => (disjoint_left.mp (hdisj hl) hxU) (hWU k hx'))
      · simp
    rw [hθ]
    exact hread k x hx'

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_period_phase_cover
