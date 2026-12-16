import Proof.WolffDeterministicCellCorrector
import Proof.WolffParametricCellInverse

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The amplitude-scaled cell correction preserves simultaneous changes
at the same auxiliary-parameter order. -/
theorem exists_scaledJointCellCorrector_parametric_difference
    {p : ℝ} (hp : 1 < p)
    (b θ u v : ℝ × P → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (F G A : (ℝ × P) × ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hFp : ∀ q : ℝ × P, Periodic (fun s => F (q,s)) (period p))
    (hGp : ∀ q : ℝ × P, Periodic (fun s => G (q,s)) (period p))
    {j : ℕ} (hj : 0 < j) (heq : ∀ q s, F (q,s) - G (q,s) = q.1^j * A (q,s)) :
    let b' (q : ℝ × P) := b q + q.1^j * u q
    let θ' (q : ℝ × P) := θ q + q.1^j * v q
    ∃ W : (ℝ × P) × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ q s,
      scaledJointCellCorrector hp b' θ' F (q,s) -
        scaledJointCellCorrector hp b θ G (q,s) = q.1^j * W (q,s) := by
  intro b' θ'
  obtain ⟨K,hK,heK⟩ := exists_jointShiftedCellInverse_parametric_difference hp F G A θ v
    hF hG hA hθ hv hFp hGp hj (fun t q s => heq (t,q) s)
  let Q := ℝ × (P × ℝ)
  let pack (z : Q) : (ℝ × P) × ℝ := ((z.1,z.2.1),z.2.2)
  let unpack (z : (ℝ × P) × ℝ) : Q := (z.1.1,z.1.2,z.2)
  have hpack : ContDiff ℝ (⊤ : ℕ∞) pack :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hunpack : ContDiff ℝ (⊤ : ℕ∞) unpack :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let C (s : ℝ) := -((Real.exp s) ^ (p-2))⁻¹
  have hC : ContDiff ℝ (⊤ : ℕ∞) C :=
    ((Real.contDiff_exp.rpow_const_of_ne fun x => (Real.exp_pos x).ne').inv
      (fun _ => (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne')).neg
  let x (z : Q) := (b (pack z).1, jointShiftedCellInverse hp θ G (pack z))
  let d (z : Q) := (u (pack z).1, K (pack z))
  have hG₀ : ContDiff ℝ (⊤ : ℕ∞) (jointShiftedCellInverse hp θ G) :=
    (joint_shifted_projected_cell_corrector hp θ G hθ hG hGp).1
  have hx : ContDiff ℝ (⊤ : ℕ∞) x :=
    (hb.comp (contDiff_fst.comp hpack)).prodMk (hG₀.comp hpack)
  have hd : ContDiff ℝ (⊤ : ℕ∞) d :=
    (hu.comp (contDiff_fst.comp hpack)).prodMk (hK.comp hpack)
  let f (z : Q × (ℝ × ℝ)) := C z.2.1 * z.2.2
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (hC.comp (contDiff_fst.comp contDiff_snd)).mul (contDiff_snd.comp contDiff_snd)
  obtain ⟨W,hW,heW,_⟩ := exists_parametric_scaled_correction_factor f x d hf hx hd hj
  refine ⟨W ∘ unpack, hW.comp hunpack, fun q s => ?_⟩
  have he : jointShiftedCellInverse hp θ' F (q,s) =
      jointShiftedCellInverse hp θ G (q,s) + q.1^j * K (q,s) := by
    have he₀ := sub_eq_iff_eq_add.mp (heK q.1 q.2 s)
    simpa only [add_comm] using he₀
  simp only [scaledJointCellCorrector, he]
  exact heW (q.1,q.2,s)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaledJointCellCorrector_parametric_difference
