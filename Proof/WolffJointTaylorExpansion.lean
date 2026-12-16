import Proof.WolffSmoothTaylorFactor

open scoped ContDiff BigOperators

namespace PLaplaceGenus.Wolff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Taylor's polynomial in wavelength, before evaluation in the slow
and periodic parameters. -/
noncomputable def jointWavelengthTaylor (f : ℝ × X → ℝ) (N : ℕ) (z : ℝ × X) : ℝ :=
  ∑ j ∈ Finset.range (N+1), z.1 ^ j * (iteratedDeriv j (fun h => f (h,z.2)) 0 / (j.factorial : ℝ))

theorem contDiff_jointWavelengthTaylor (f : ℝ × X → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (jointWavelengthTaylor f N) := by
  unfold jointWavelengthTaylor
  apply ContDiff.sum
  intro j _
  have h := contDiff_joint_wavelength_deriv f hf j
  have hc := h.comp (contDiff_const.prodMk contDiff_snd :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X => ((0 : ℝ),z.2)))
  exact (contDiff_fst.pow j).mul (hc.div_const _)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem iteratedDeriv_jointWavelengthTaylor_at_zero
    (f : ℝ × X → ℝ) (N : ℕ) (x : X) {n : ℕ} (hn : n ≤ N) :
    iteratedDeriv n (fun h => jointWavelengthTaylor f N (h,x)) 0 =
      iteratedDeriv n (fun h => f (h,x)) 0 := by
  let a (j : ℕ) := iteratedDeriv j (fun h => f (h,x)) 0 / (j.factorial : ℝ)
  change iteratedDeriv n (fun h : ℝ => ∑ j ∈ Finset.range (N+1), h ^ j * a j) 0 = _
  rw [iteratedDeriv_fun_sum (f := fun j h => h ^ j * a j) (fun j _ =>
    ((contDiff_id.pow j).mul contDiff_const).contDiffAt)]
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single n]
  · simp only [ite_true]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    dsimp [a]
    rw [mul_comm (n.factorial : ℝ), div_mul_cancel₀ _ hfac]
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim

/-- The exact finite expansion has a jointly smooth factor multiplying
the first omitted power. In particular it can be differentiated in
the parameters without lowering its wavelength order. -/
theorem exists_joint_wavelength_taylor_expansion (f : ℝ × X → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (N : ℕ) :
    ∃ G : ℝ × X → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ h x, f (h,x) = jointWavelengthTaylor f N (h,x) + h ^ (N+1) * G (h,x) := by
  let g := jointWavelengthTaylor f N
  have hg := contDiff_jointWavelengthTaylor f hf N
  have hvanishes (x : X) (n : ℕ) (hn : n ≤ N) :
      iteratedDeriv n (fun h => (f - g) (h,x)) 0 = 0 := by
    have hf' : ContDiff ℝ n (fun h => f (h,x)) :=
      (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hg' : ContDiff ℝ n (fun h => g (h,x)) :=
      (hg.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
    change iteratedDeriv n ((fun h => f (h,x)) - fun h => g (h,x)) 0 = 0
    rw [iteratedDeriv_sub hf'.contDiffAt hg'.contDiffAt,
      iteratedDeriv_jointWavelengthTaylor_at_zero f N x hn, sub_self]
  obtain ⟨G,hG,hGval⟩ := exists_smooth_wavelength_pow_factor (f-g) (hf.sub hg) N hvanishes
  exact ⟨G,hG,fun h x => (sub_eq_iff_eq_add.mp (hGval h x)).trans (add_comm ..)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_joint_wavelength_taylor_expansion
