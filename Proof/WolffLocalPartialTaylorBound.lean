import Proof.WolffJointTaylorExpansion
import Proof.WolffPartialTaylorBound

open Set Filter Function
open scoped ContDiff Topology BigOperators

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Vanishing of the wavelength jet on an open slow region gives the
same order for all slow and phase derivatives on compact subsets. -/
theorem exists_uniform_periodic_partialTaylor_bound_on (f : ℝ × (P × ℝ) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {U K : Set P} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {b T : ℝ} (hT : 0 < T)
    (hper : ∀ h q, Periodic (fun s => f (h,q,s)) T) (N k : ℕ)
    (hzero : ∀ q ∈ U, ∀ s i, i ≤ N → iteratedDeriv i (fun h => f (h,q,s)) 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 b, ∀ q ∈ K, ∀ s : ℝ,
      ‖iteratedFDeriv ℝ k (fun x => f (h,x)) (q,s)‖ ≤ C * h ^ (N+1) := by
  obtain ⟨G,hG,he⟩ := exists_joint_wavelength_taylor_expansion f hf N
  have hp (h : ℝ) (q : P) : Periodic (fun s => jointWavelengthTaylor f N (h,q,s)) T := by
    intro s
    unfold jointWavelengthTaylor
    apply Finset.sum_congr rfl
    intro j _
    change h^j * (iteratedDeriv j (fun r => f (r,q,s+T)) 0 / (j.factorial : ℝ)) =
      h^j * (iteratedDeriv j (fun r => f (r,q,s)) 0 / (j.factorial : ℝ))
    rw [show (fun r => f (r,q,s+T)) = fun r => f (r,q,s) from funext fun r => hper r q s]
  have hGp (h : ℝ) (q : P) : Periodic (fun s => G (h,q,s)) T := by
    intro s
    have hc (t : ℝ) : Continuous (fun r : ℝ => G (r,q,t)) :=
      hG.continuous.comp (continuous_id.prodMk continuous_const)
    have hne : EqOn (fun r : ℝ => G (r,q,s+T)) (fun r : ℝ => G (r,q,s)) ({0}ᶜ : Set ℝ) := by
      intro r hr
      have hn : r ≠ 0 := by simpa using hr
      apply mul_left_cancel₀ (pow_ne_zero (N+1) hn)
      have h := he r (q,s+T)
      have hperF : f (r,q,s+T) = f (r,q,s) := hper r q s
      have hperT : jointWavelengthTaylor f N (r,q,s+T) = jointWavelengthTaylor f N (r,q,s) :=
        hp r q s
      rw [hperF, hperT, he r (q,s)] at h
      exact add_left_cancel h.symm
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hc _) (hc _) hne) h
  obtain ⟨C,hC,hBound⟩ := exists_uniform_periodic_partial_jet_bound G hG hK (b := b) hT hGp k
  refine ⟨C,hC,fun h hh q hq s => ?_⟩
  have hlocal : (fun x : P × ℝ => f (h,x)) =ᶠ[𝓝 (q,s)] fun x => h^(N+1) • G (h,x) := by
    have hn : Prod.fst ⁻¹' U ∈ 𝓝 (q,s) := (hU.preimage continuous_fst).mem_nhds (hKU hq)
    filter_upwards [hn] with x hx
    have hTay : jointWavelengthTaylor f N (h,x) = 0 := by
      unfold jointWavelengthTaylor
      apply Finset.sum_eq_zero
      intro j hj
      have hq' : x.1 ∈ U := hx
      rw [hzero x.1 hq' x.2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),zero_div,mul_zero]
    rw [he, hTay, zero_add, smul_eq_mul]
  have hgs : ContDiffAt ℝ k (fun x => G (h,x)) (q,s) :=
    ((hG.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [(hlocal.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_const_smul_apply' hgs,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hh.1 _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hBound h hh q hq s) (pow_nonneg hh.1 _)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_periodic_partialTaylor_bound_on
