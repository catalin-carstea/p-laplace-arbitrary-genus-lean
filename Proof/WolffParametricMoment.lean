import Proof.WolffProjectedMomentExpansion
import Proof.WolffParametricTaylorDifference

open Function MeasureTheory
open scoped ContDiff Interval

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 1500000 in
/-- Simultaneous auxiliary-order changes of a moment's source, phase,
and normalization preserve the auxiliary order after integration. -/
theorem exists_normalizedShiftedCellMoment_parametric_difference
    {p : ℝ} (hp : 1 < p) (F G A : (ℝ × P) × ℝ → ℝ)
    (b θ u v : ℝ × P → ℝ) (φ : ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {j : ℕ} (hj : 0 < j) (heq : ∀ z, F z - G z = z.1.1^j * A z) :
    let M (B Θ : ℝ × P → ℝ) (S : (ℝ × P) × ℝ → ℝ) (q : ℝ × P) :=
      shiftedCellPair hp (Θ q) (fun s => S (q,s)) (fun s => φ (s+Θ q)) /
        (Real.pi * p * Real.exp (B q) ^ (p-1))
    ∃ W : ℝ × P → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ q,
      M (fun z => b z + z.1^j * u z) (fun z => θ z + z.1^j * v z) F q -
        M b θ G q = q.1^j * W q := by
  intro M
  let Q := ℝ × (P × ℝ)
  let pair (z : Q) : (ℝ × P) × ℝ := ((z.1,z.2.1),z.2.2)
  let x (z : Q) : ℝ × (ℝ × ℝ) := (G (pair z), b (pair z).1, z.2.2 + θ (pair z).1)
  let d (z : Q) : ℝ × (ℝ × ℝ) := (A (pair z), u (pair z).1, v (pair z).1)
  have hx : ContDiff ℝ (⊤ : ℕ∞) x := by dsimp only [x,pair,Q]; fun_prop
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := by dsimp only [d,pair,Q]; fun_prop
  let Z (B : ℝ) := Real.pi * p * Real.exp B ^ (p-1)
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z :=
    contDiff_const.mul (Real.contDiff_exp.rpow_const_of_ne fun B => (Real.exp_pos B).ne')
  have hZne (B : ℝ) : Z B ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero (lt_trans zero_lt_one hp).ne')
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  let integrand (z : ℝ × (ℝ × ℝ)) := cellWeight hp z.2.2 * z.1 * φ z.2.2 / Z z.2.1
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (ℝ × ℝ) => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (ℝ × ℝ) => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hI : ContDiff ℝ (⊤ : ℕ∞) integrand :=
    ((((cellWeight_smooth hp).of_le le_top).comp hS).mul contDiff_fst |>.mul (hφ.comp hS)).div
      (hZ.comp hB) (fun z => hZne z.2.1)
  let I := integrand ∘ (Prod.snd : Q × (ℝ × (ℝ × ℝ)) → ℝ × (ℝ × ℝ))
  have hI' : ContDiff ℝ (⊤ : ℕ∞) I := hI.comp contDiff_snd
  obtain ⟨K,hK,hKe,_⟩ := exists_parametric_scaled_correction_factor I x d hI' hx hd hj
  let unpack (z : (ℝ × P) × ℝ) : Q := (z.1.1,z.1.2,z.2)
  have hunpack : ContDiff ℝ (⊤ : ℕ∞) unpack := by dsimp only [unpack,Q]; fun_prop
  let R := K ∘ unpack
  have hR : ContDiff ℝ (⊤ : ℕ∞) R := hK.comp hunpack
  let eval (q : ℝ × P) : (ℝ × P) × ℝ := (q,period p)
  have heval : ContDiff ℝ (⊤ : ℕ∞) eval := contDiff_id.prodMk contDiff_const
  let W := (fun z : (ℝ × P) × ℝ => ∫ s in (0 : ℝ)..z.2, R (z.1,s)) ∘ eval
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := (contDiff_joint_primitive R hR).comp heval
  refine ⟨W,hW,?_⟩
  intro q
  let b' := b q + q.1^j * u q
  let θ' := θ q + q.1^j * v q
  let a (s : ℝ) := cellWeight hp (s+θ') * F (q,s) * φ (s+θ') / Z b'
  let c (s : ℝ) := cellWeight hp (s+θ q) * G (q,s) * φ (s+θ q) / Z (b q)
  have hcont (S : (ℝ × P) × ℝ → ℝ) (hS : Continuous S) (shift amp : ℝ) :
      Continuous (fun s => cellWeight hp (s+shift) * S (q,s) * φ (s+shift) / Z amp) :=
    ((((cellWeight_smooth hp).continuous.comp (continuous_id.add continuous_const)).mul
      (hS.comp (continuous_const.prodMk continuous_id))).mul
      (hφ.continuous.comp (continuous_id.add continuous_const))).div_const _
  have he (s : ℝ) : a s - c s = q.1^j * R (q,s) := by
    have hFv : G (q,s) + q.1^j * A (q,s) = F (q,s) := by
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp (heq (q,s))).symm
    have hk :
        cellWeight hp (s+θ') * (G (q,s) + q.1^j * A (q,s)) * φ (s+θ') / Z b' -
          c s = q.1^j * R (q,s) := by
      simpa only [a,c,b',θ',R,unpack,I,comp_apply,integrand,x,d,pair,Prod.add_def,Prod.smul_mk,smul_eq_mul, add_assoc]
        using hKe (q.1,q.2,s)
    rw [hFv] at hk
    exact hk
  change (∫ s in (0 : ℝ)..period p, _) / Z b' -
    (∫ s in (0 : ℝ)..period p, _) / Z (b q) = q.1^j * W q
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div]
  change (∫ s in (0 : ℝ)..period p, a s) - (∫ s in (0 : ℝ)..period p, c s) = _
  rw [← intervalIntegral.integral_sub ((hcont _ hF.continuous θ' b').intervalIntegrable 0 (period p))
    ((hcont _ hG.continuous (θ q) (b q)).intervalIntegrable 0 (period p))]
  calc
    _ = ∫ s in (0 : ℝ)..period p, q.1^j * R (q,s) :=
      intervalIntegral.integral_congr fun s _ => he s
    _ = _ := intervalIntegral.integral_const_mul _ _

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_normalizedShiftedCellMoment_parametric_difference
