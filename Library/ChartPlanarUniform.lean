import ChartPlanarPower

/-!
# A uniform exponent on a compact set

`exists_uniform_critOrder` : if `h` is analytic at every point of a compact `C`, has only simple
`c₀`-points on `C`, and `h'` vanishes identically near no point of `C`, then for all large `D` the
phase `(h - c₀)^D` satisfies `CritOrderLE · z D` at every `z ∈ C` (`D` bounds the orders of the
finitely many critical points of `h` near `C`).
-/

open Set Filter Function Complex Metric
open scoped Topology

noncomputable section

namespace PLaplaceGenus

namespace DegeneratePhase

theorem CritOrderLE.mono {φ : ℂ → ℂ} {z : ℂ} {D D' : ℝ} (h : CritOrderLE φ z D) (hD : D ≤ D') :
    CritOrderLE φ z D' := by
  obtain ⟨m, hm, g, hg, hg0, hψ⟩ := h
  exact ⟨m, hm.trans hD, g, hg, hg0, hψ⟩

/-- A normal form of `h'` at a point where `h'` does not vanish identically nearby. -/
theorem exists_critOrderLE_of_not_eventually {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z)
    (hnc : ¬ (deriv h =ᶠ[𝓝 z] 0)) : ∃ m : ℕ, CritOrderLE h z (m + 1) := by
  obtain ⟨m, g, hg, hg0, hψ⟩ := hh.deriv.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnc
  exact ⟨m, m, le_rfl, g, hg, hg0, hψ.mono fun u hu => by rw [hu, smul_eq_mul]⟩

/-- **A uniform exponent on a compact set.** -/
theorem exists_uniform_critOrder {h : ℂ → ℂ} {C : Set ℂ} (hC : IsCompact C) {c₀ : ℂ}
    (hh : ∀ z ∈ C, AnalyticAt ℂ h z) (hsimple : ∀ z ∈ C, h z = c₀ → deriv h z ≠ 0)
    (hnc : ∀ z ∈ C, ¬ (deriv h =ᶠ[𝓝 z] 0)) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → 1 ≤ D → ∀ z ∈ C,
      CritOrderLE (fun v => (h v - c₀) ^ D) z D := by
  have hloc := fun z (hz : z ∈ C) => exists_critOrderLE_of_not_eventually (hh z hz) (hnc z hz)
  choose! m hm using hloc
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover
    (fun x => {z' | CritOrderLE h z' ((m x : ℝ) + 1)})
    fun x hx => critOrderLE_eventually (by
      have := (Nat.cast_nonneg (m x) : (0 : ℝ) ≤ m x); linarith) (hm x hx)
  refine ⟨∑ x ∈ t, (m x + 1), fun D hD hD1 z hz => ?_⟩
  by_cases hzc : h z = c₀
  · exact critOrderLE_pow_sub_of_simple hD1 (hh z hz) hzc (hsimple z hz hzc)
  · obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    refine critOrderLE_pow_sub_of_ne hD1 (hh z hz) hzc (CritOrderLE.mono hzx ?_)
    have h1 : m x + 1 ≤ ∑ x ∈ t, (m x + 1) :=
      Finset.single_le_sum (f := fun x => m x + 1) (fun _ _ => Nat.zero_le _) hxt
    exact_mod_cast h1.trans hD

end DegeneratePhase

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.exists_critOrderLE_of_not_eventually
#print axioms PLaplaceGenus.DegeneratePhase.exists_uniform_critOrder
