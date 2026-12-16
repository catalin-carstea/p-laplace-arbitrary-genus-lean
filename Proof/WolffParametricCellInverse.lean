import Proof.WolffParametricPhaseTranslation
import Proof.WolffJointCellInverseLinearity

open Function Filter Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private abbrev Q (P : Type*) := ℝ × P

omit [NormedSpace ℝ P] in
private theorem parametric_factor_periodic {T : ℝ} {j : ℕ}
    {F G A : Q P × ℝ → ℝ} (hA : Continuous A)
    (hF : ∀ z : Q P, Periodic (fun s => F (z,s)) T)
    (hG : ∀ z : Q P, Periodic (fun s => G (z,s)) T)
    (heq : ∀ z : Q P, ∀ s, F (z,s) - G (z,s) = z.1^j * A (z,s)) :
    ∀ z : Q P, Periodic (fun s => A (z,s)) T := by
  rintro ⟨t,q⟩ s
  have he (t' : ℝ) (ht' : t' ≠ 0) : A ((t',q),s+T) = A ((t',q),s) := by
    apply mul_left_cancel₀ (pow_ne_zero j ht')
    rw [← heq (t',q) (s+T), ← heq (t',q) s]
    exact congrArg₂ (· - ·) (hF (t',q) s) (hG (t',q) s)
  by_cases ht : t = 0
  · subst t
    have h₁ : Continuous (fun t : ℝ => A ((t,q),s+T)) :=
      hA.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have h₂ : Continuous (fun t : ℝ => A ((t,q),s)) :=
      hA.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hclosed := isClosed_eq h₁ h₂
    have hsubset : ({0} : Set ℝ)ᶜ ⊆ {t | A ((t,q),s+T) = A ((t,q),s)} :=
      fun t ht => he t (by simpa using ht)
    apply hclosed.closure_subset_iff.2 hsubset
    rw [(dense_compl_singleton (0 : ℝ)).closure_eq]
    trivial
  · exact he t ht

private theorem translate_parametric {F : Q P × ℝ → ℝ} {θ : Q P → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    ContDiff ℝ (⊤ : ℕ∞) (jointCellTranslate θ F) :=
  hF.comp (contDiff_fst.prodMk (contDiff_snd.add (hθ.comp contDiff_fst)))

set_option maxHeartbeats 1200000 in
/-- Simultaneous perturbations of phase shift and source preserve their
auxiliary-parameter order under the normalized periodic cell inverse. -/
theorem exists_jointShiftedCellInverse_parametric_difference
    {p : ℝ} (hp : 1 < p) (F G A : Q P × ℝ → ℝ) (θ δ : Q P → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hδ : ContDiff ℝ (⊤ : ℕ∞) δ)
    (hFp : ∀ z : Q P, Periodic (fun s => F (z,s)) (period p))
    (hGp : ∀ z : Q P, Periodic (fun s => G (z,s)) (period p))
    {j : ℕ} (hj : 0 < j)
    (heq : ∀ t q s, F ((t,q),s) - G ((t,q),s) = t^j * A ((t,q),s)) :
    let θ' : Q P → ℝ := fun z => θ z + z.1^j * δ z
    ∃ W : Q P × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ t q s,
      jointShiftedCellInverse hp θ' F ((t,q),s) -
        jointShiftedCellInverse hp θ G ((t,q),s) = t^j * W ((t,q),s) := by
  intro θ'
  have hθ' : ContDiff ℝ (⊤ : ℕ∞) θ' := hθ.add ((contDiff_fst.pow j).mul hδ)
  let F₀ := jointCellTranslate (-θ') F
  let G₀ := jointCellTranslate (-θ) G
  have hF₀ := translate_parametric hF hθ'.neg
  have hG₀ := translate_parametric hG hθ.neg
  obtain ⟨B,hB,heB₀⟩ :=
    exists_jointCellTranslate_parametric_difference
      (fun z : ℝ × (P × ℝ) => F ((z.1,z.2.1),z.2.2))
      (fun z : ℝ × (P × ℝ) => G ((z.1,z.2.1),z.2.2))
      (fun z : ℝ × (P × ℝ) => A ((z.1,z.2.1),z.2.2))
      (-θ) (-δ)
      (hG.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd) |>.prodMk
        (contDiff_snd.comp contDiff_snd)))
      (hA.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd) |>.prodMk
        (contDiff_snd.comp contDiff_snd))) hθ.neg hδ.neg hj heq
  let B₀ (z : Q P × ℝ) := B (z.1.1,z.1.2,z.2)
  have hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀ := hB.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have heB (z : Q P) (s : ℝ) : F₀ (z,s) - G₀ (z,s) = z.1^j * B₀ (z,s) := by
    have he := heB₀ z.1 z.2 s
    change F (z, s + (-θ z + z.1^j * (-δ z))) - G (z, s + -θ z) = _ at he
    simpa only [F₀, G₀, B₀, jointCellTranslate, Pi.neg_apply, θ', ← neg_add, mul_neg] using he
  have hF₀p (z : Q P) : Periodic (fun s => F₀ (z,s)) (period p) := fun s => by
    change F (z,s+period p+(-θ') z) = F (z,s+(-θ') z)
    rw [add_right_comm]
    exact hFp z _
  have hG₀p (z : Q P) : Periodic (fun s => G₀ (z,s)) (period p) := fun s => by
    change G (z,s+period p+(-θ) z) = G (z,s+(-θ) z)
    rw [add_right_comm]
    exact hGp z _
  have hB₀p := parametric_factor_periodic hB₀.continuous hF₀p hG₀p heB
  let K := jointShiftedCellInverse hp (0 : Q P → ℝ)
  have hK {U : Q P × ℝ → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U)
      (hUp : ∀ z : Q P, Periodic (fun s => U (z,s)) (period p)) :
      ContDiff ℝ (⊤ : ℕ∞) (K U) := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Q P => (0 : ℝ)) := contDiff_const
    exact (joint_shifted_projected_cell_corrector hp (fun _ : Q P => 0) U h0 hU hUp).1
  have heK (z : Q P) (s : ℝ) : K F₀ (z,s) - K G₀ (z,s) = z.1^j * K B₀ (z,s) := by
    have hFun : F₀ - G₀ = fun x => x.1.1^j * B₀ x := funext fun x => heB x.1 x.2
    calc
      K F₀ (z,s) - K G₀ (z,s) = K (F₀ - G₀) (z,s) :=
        (jointShiftedCellInverse_sub hp 0 F₀ G₀ hF₀ hG₀ z s).symm
      _ = K (fun x => x.1.1^j * B₀ x) (z,s) := congrArg (fun U => K U (z,s)) hFun
      _ = z.1^j * K B₀ (z,s) :=
        jointShiftedCellInverse_const_mul hp (0 : Q P → ℝ) (fun x : Q P => x.1^j) B₀ z s
  obtain ⟨W,hW,heW⟩ := exists_jointCellTranslate_parametric_difference
      (fun z : ℝ × (P × ℝ) => K F₀ ((z.1,z.2.1),z.2.2))
      (fun z : ℝ × (P × ℝ) => K G₀ ((z.1,z.2.1),z.2.2))
      (fun z : ℝ × (P × ℝ) => K B₀ ((z.1,z.2.1),z.2.2)) θ δ
      ((hK hG₀ hG₀p).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd) |>.prodMk
        (contDiff_snd.comp contDiff_snd)))
      ((hK hB₀ hB₀p).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd) |>.prodMk
        (contDiff_snd.comp contDiff_snd))) hθ hδ hj (fun t q s => heK (t,q) s)
  refine ⟨fun z => W (z.1.1,z.1.2,z.2), hW.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)), fun t q s => ?_⟩
  have hZero (U : Q P × ℝ → ℝ) : jointCellTranslate (0 : Q P → ℝ) U = U := by
    funext x
    simp [jointCellTranslate]
  simpa only [K, F₀, G₀, jointShiftedCellInverse, hZero, jointCellTranslate, Pi.neg_apply, Pi.zero_apply,
    neg_zero, add_zero, θ'] using heW t q s

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_jointShiftedCellInverse_parametric_difference
