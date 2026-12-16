import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact

open Set

namespace PLaplaceGenus.Wolff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taking finitely many wavelength derivatives preserves joint
smoothness of the wavelength, slow variables and phase. -/
theorem contDiff_joint_wavelength_deriv (f : ℝ × P → E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × P => iteratedDeriv n (fun t => f (t,z.2)) z.1) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let G (z : ℝ × P) := iteratedDeriv n (fun t => f (t,z.2)) z.1
    have he (z : ℝ × P) : iteratedDeriv (n + 1) (fun t => f (t,z.2)) z.1 =
        fderiv ℝ G z (1, 0) := by
      rw [iteratedDeriv_succ]
      have hline : HasDerivAt (fun t : ℝ => (t,z.2)) ((1 : ℝ), (0 : P)) z.1 :=
        (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
      have hG := (ih.differentiable (by simp) z).hasFDerivAt
      have h := hG.comp_hasDerivAt_of_eq z.1 hline (by simp)
      exact h.deriv
    simp_rw [he]
    exact (ih.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Vanishing wavelength Taylor coefficients give a uniform error on a
compact parameter set, with one constant for the entire set. -/
theorem exists_uniform_taylor_bound_of_vanishing (f : ℝ × P → E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : Set P} (hK : IsCompact K)
    {b : ℝ} (hb : 0 < b) (n : ℕ)
    (hzero : ∀ q ∈ K, ∀ i ≤ n, iteratedDeriv i (fun h => f (h,q)) 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ h ∈ Icc 0 b, ‖f (h,q)‖ ≤ C * h ^ (n + 1) := by
  have hG := (contDiff_joint_wavelength_deriv f hf (n + 1)).continuous.norm
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod hK).bddAbove_image
    hG.continuousOn
  let C : ℝ := max M 0
  refine ⟨C / (n.factorial : ℝ), by dsimp [C]; positivity, ?_⟩
  intro q hq h hh
  let g (h : ℝ) := f (h,q)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_id.prodMk contDiff_const)
  have hgn (i : ℕ) : ContDiff ℝ i g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hd (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 b) :
      iteratedDerivWithin i g (Icc 0 b) t = iteratedDeriv i g t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb) (hgn i).contDiffAt ht
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 b) : ‖iteratedDerivWithin (n + 1) g (Icc 0 b) t‖ ≤ C := by
    rw [hd _ t ht]
    have hpair : (t,q) ∈ Icc (0 : ℝ) b ×ˢ K := ⟨ht,hq⟩
    exact (hM (mem_image_of_mem _ hpair)).trans (le_max_left ..)
  have htaylor : taylorWithinEval g n (Icc 0 b) 0 h = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hd i 0 ⟨le_rfl, hb.le⟩, hzero q hq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), smul_zero]
  have hgs : ContDiffOn ℝ ((n : ℕ∞) + 1) g (Icc 0 b) := by
    exact_mod_cast (hgn (n + 1)).contDiffOn
  have hbound := taylor_mean_remainder_bound hb.le hgs hh hnorm
  rw [htaylor, sub_zero, sub_zero, mul_div_right_comm] at hbound
  exact hbound

/-- The uniform error bound on one profile period holds for every real phase.
The slow parameters can include an independent parameter that is later set
equal to the wavelength. -/
theorem exists_uniform_periodic_taylor_bound_of_vanishing (f : ℝ × (P × ℝ) → E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : Set P} (hK : IsCompact K)
    {b T : ℝ} (hb : 0 < b) (hT : 0 < T) (n : ℕ)
    (hper : ∀ q ∈ K, ∀ h ∈ Icc 0 b, Function.Periodic (fun s => f (h,q,s)) T)
    (hzero : ∀ q ∈ K, ∀ s ∈ Icc 0 T, ∀ i ≤ n,
      iteratedDeriv i (fun h => f (h,q,s)) 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ h ∈ Icc 0 b, ∀ s : ℝ, ‖f (h,q,s)‖ ≤ C * h ^ (n + 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_taylor_bound_of_vanishing f hf
    (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))) hb n
    (fun q hq i hi => hzero q.1 hq.1 q.2 hq.2 i hi)
  refine ⟨C, hC, ?_⟩
  intro q hq h hh s
  obtain ⟨s₀, hs₀, hsame⟩ := (hper q hq h hh).exists_mem_Ico₀ hT s
  change f (h,q,s) = f (h,q,s₀) at hsame
  rw [hsame]
  exact hbound (q,s₀) ⟨hq, Ico_subset_Icc_self hs₀⟩ h hh

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_taylor_bound_of_vanishing
#print axioms PLaplaceGenus.Wolff.exists_uniform_periodic_taylor_bound_of_vanishing
