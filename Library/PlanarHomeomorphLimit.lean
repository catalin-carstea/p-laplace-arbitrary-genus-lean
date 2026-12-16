module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences

public section

open Filter Function Set TopologicalSpace Metric
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- Locally uniform limits of planar homeomorphisms with a fixed
continuous inverse modulus retain a global continuous inverse.
The inverses converge locally uniformly as well. -/
theorem exists_homeomorph_of_locally_uniform_limit_with_inverse_modulus
    {e : ℕ → ℂ ≃ₜ ℂ} {χ : ℂ → ℂ} (hχ : IsProperMap χ)
    (h : ∀ R : ℝ, TendstoUniformlyOn (fun n => (e n : ℂ → ℂ)) χ atTop (closedBall 0 R))
    {ω : ℝ → ℝ} (hω : Continuous ω) (hω0 : ω 0 = 0)
    (hInv : ∀ᶠ n in atTop, ∀ z w, dist ((e n).symm z) ((e n).symm w) ≤ ω (dist z w)) :
    ∃ E : ℂ ≃ₜ ℂ, ⇑E = χ ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun n => ((e n).symm : ℂ → ℂ)) E.symm atTop (closedBall 0 R) := by
  have hP (z : ℂ) : Tendsto (fun n => e n z) atTop (𝓝 (χ z)) :=
    (h (dist z 0)).tendsto_at (mem_closedBall.2 le_rfl)
  have hInject : Injective χ := by
    intro z w hzw
    have ht : Tendsto (fun n => dist (e n z) (e n w)) atTop (𝓝 0) := by
      simpa only [hzw, dist_self] using (hP z).dist (hP w)
    have ht' : Tendsto (fun n => ω (dist (e n z) (e n w))) atTop (𝓝 0) := by
      simpa only [hω0, Function.comp_def] using hω.continuousAt.tendsto.comp ht
    have hd : dist z w ≤ 0 := ge_of_tendsto ht' (hInv.mono fun n hn => by
      simpa only [Homeomorph.symm_apply_apply] using hn (e n z) (e n w))
    exact dist_eq_zero.1 (le_antisymm hd dist_nonneg)
  have hSurj : Surjective χ := by
    intro y
    let x := fun n => (e n).symm y
    let d := dist y (χ 0) + 1
    have hd : ∀ᶠ n in atTop, dist y (e n 0) ≤ d := by
      have hNear := (Metric.tendsto_nhds.1 (hP 0)) 1 (by norm_num)
      filter_upwards [hNear] with n hn
      have ht := dist_triangle y (χ 0) (e n 0)
      rw [dist_comm (χ 0)] at ht
      exact ht.trans (add_le_add_right hn.le _)
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d)).exists_bound_of_continuousOn hω.continuousOn
    have hX : ∀ᶠ n in atTop, x n ∈ closedBall (0 : ℂ) L := by
      filter_upwards [hd, hInv] with n hn hInvn
      have hB := hInvn y (e n 0)
      rw [Homeomorph.symm_apply_apply] at hB
      exact mem_closedBall.2 (hB.trans ((le_abs_self _).trans (hL _ ⟨dist_nonneg, hn⟩)))
    obtain ⟨z, _, j, hj, hz⟩ := (isCompact_closedBall (0 : ℂ) L).tendsto_subseq' hX.frequently
    have ht : Tendsto (fun n => χ (x n)) atTop (𝓝 y) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h L) ε hε, hX] with n hn hx
      simpa only [Homeomorph.apply_symm_apply, x] using hn (x n) hx
    refine ⟨z, ?_⟩
    exact tendsto_nhds_unique (hχ.continuous.continuousAt.tendsto.comp hz) (ht.comp hj.tendsto_atTop)
  let E := (Equiv.ofBijective χ ⟨hInject, hSurj⟩).toHomeomorphOfContinuousClosed
    hχ.continuous hχ.isClosedMap
  refine ⟨E, rfl, fun R => ?_⟩
  obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : ℂ) R).image E.symm.continuous).isBounded.subset_closedBall 0
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hω.continuousAt ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h L) δ hδ, hInv] with n hn hInvn z hz
  have hEz : E.symm z ∈ closedBall 0 L := hL ⟨z, hz, rfl⟩
  have he : χ (E.symm z) = z := E.apply_symm_apply z
  have ht : dist z (e n (E.symm z)) < δ := by
    simpa only [he] using hn (E.symm z) hEz
  have hb := hInvn z (e n (E.symm z))
  rw [Homeomorph.symm_apply_apply] at hb
  have hw := hd (show dist (dist z (e n (E.symm z))) 0 < δ by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using ht)
  rw [hω0, Real.dist_eq, sub_zero] at hw
  rw [dist_comm]
  exact hb.trans_lt ((le_abs_self _).trans_lt hw)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_homeomorph_of_locally_uniform_limit_with_inverse_modulus
