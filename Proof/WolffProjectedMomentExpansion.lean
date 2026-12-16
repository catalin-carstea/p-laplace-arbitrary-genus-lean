import Proof.WolffScaledCellCorrector
import Proof.WolffJointProfileResidual
import Proof.WolffJointTaylorExpansion

open Function MeasureTheory
open scoped Interval ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 1200000 in
/-- Differentiating a shifted cell moment in the slow parameters uses
the same fixed integral window as the unshifted moment. -/
theorem contDiff_shiftedCellMoment {p : ℝ} (hp : 1 < p)
    (θ : P → ℝ) (F : P × ℝ → ℝ) (u : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => shiftedCellPair hp (θ q) (fun s => F (q,s)) (fun s => u (s+θ q))) := by
  let S (x : P × ℝ) := x.2 + θ x.1
  let G (x : P × ℝ) := cellWeight hp (S x) * F x * u (S x)
  have hS : ContDiff ℝ (⊤ : ℕ∞) S := by unfold S; fun_prop
  have hW : ContDiff ℝ (⊤ : ℕ∞) (cellWeight hp) := (cellWeight_smooth hp).of_le le_top
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := ((hW.comp hS).mul hF).mul (hu.comp hS)
  let eval (q : P) : P × ℝ := (q,period p)
  have hEval : ContDiff ℝ (⊤ : ℕ∞) eval :=
    contDiff_id.prodMk contDiff_const
  change ContDiff ℝ (⊤ : ℕ∞) ((fun z : P × ℝ =>
    ∫ s in (0 : ℝ)..z.2, G (z.1,s)) ∘ eval)
  exact (contDiff_joint_primitive G hG).comp hEval

private theorem shiftedCellPair_add_left {p : ℝ} (hp : 1 < p) (θ : ℝ) (a b u : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) :
    shiftedCellPair hp θ (a+b) u = shiftedCellPair hp θ a u + shiftedCellPair hp θ b u := by
  let m (s : ℝ) := cellWeight hp (s+θ)
  have hm : Continuous m := (cellWeight_smooth hp).continuous.comp (continuous_id.add continuous_const)
  have h₁ : IntervalIntegrable (fun s => m s * a s * u s) volume 0 (period p) :=
    ((hm.mul ha).mul hu).intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun s => m s * b s * u s) volume 0 (period p) :=
    ((hm.mul hb).mul hu).intervalIntegrable ..
  unfold shiftedCellPair
  rw [← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_congr
  intro s _
  change m s * (a s+b s) * u s = m s * a s * u s + m s * b s * u s
  ring

set_option maxHeartbeats 1200000 in
/-- The normalized moment of the residual has the exact first
coefficient of its flux residual under the same moment, followed by
a jointly smooth factor of order two. -/
theorem exists_shiftedCellMoment_first_order_factor {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (F : ℝ × (P × ℝ) → ℝ) (u : ℝ → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hzero : ∀ x, F (0,x) = 0) :
    let Z (q : P) := Real.pi * p * Real.exp (b q) ^ (p-1)
    let moment (h : ℝ) (q : P) :=
      shiftedCellPair hp (θ q) (fun s => F (h,q,s)) (fun s => u (s+θ q)) / Z q
    let first (q : P) :=
      shiftedCellPair hp (θ q) (fun s => wavelengthCoefficient F 1 (q,s)) (fun s => u (s+θ q)) / Z q
    ∃ G : ℝ × P → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ h q, moment h q = h * first q + h ^ 2 * G (h,q) := by
  let Z (q : P) := Real.pi * p * Real.exp (b q) ^ (p-1)
  have hpow : ContDiff ℝ (⊤ : ℕ∞) (fun q => Real.exp (b q) ^ (p-1)) :=
    hb.exp.rpow_const_of_ne (fun q => (Real.exp_pos (b q)).ne')
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z := contDiff_const.mul hpow
  have hZne : ∀ q, Z q ≠ 0 := fun q => mul_ne_zero
    (mul_ne_zero Real.pi_ne_zero (lt_trans zero_lt_one hp).ne')
    (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  obtain ⟨G,hG,hEq⟩ := exists_joint_wavelength_taylor_expansion F hF 1
  let L (x : (ℝ × P) × ℝ) : ℝ × (P × ℝ) := (x.1.1,x.1.2,x.2)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let R (x : ℝ × P) :=
    shiftedCellPair hp (θ x.2) (fun s => G (x.1,x.2,s)) (fun s => u (s+θ x.2)) / Z x.2
  have hR : ContDiff ℝ (⊤ : ℕ∞) R :=
    (contDiff_shiftedCellMoment hp (θ ∘ Prod.snd) (G ∘ L) u
      (hθ.comp contDiff_snd) (hG.comp hL) hu).div (hZ.comp contDiff_snd) (fun x => hZne x.2)
  refine ⟨R,hR,fun h q => ?_⟩
  let C (s : ℝ) := wavelengthCoefficient F 1 (q,s)
  have he (s : ℝ) : F (h,q,s) = h * C s + h ^ 2 * G (h,q,s) := by
    rw [hEq h (q,s)]
    simp [jointWavelengthTaylor, Finset.sum_range_succ, C, wavelengthCoefficient, hzero]
  have hC : Continuous C := (contDiff_wavelengthCoefficient F hF 1).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hg : Continuous (fun s => G (h,q,s)) := hG.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hv : Continuous (fun s => u (s+θ q)) := hu.continuous.comp (continuous_id.add continuous_const)
  let a (s : ℝ) := h * C s
  let g (s : ℝ) := h ^ 2 * G (h,q,s)
  change shiftedCellPair hp (θ q) (fun s => F (h,q,s)) _ / _ = _
  rw [show (fun s => F (h,q,s)) = a+g from funext he,
    shiftedCellPair_add_left hp (θ q) a g _ (continuous_const.mul hC) (continuous_const.mul hg) hv,
    show a = (fun s => h*C s) from rfl, show g = (fun s => h^2*G (h,q,s)) from rfl,
    shiftedCellPair_const_mul_left, shiftedCellPair_const_mul_left, add_div]
  dsimp only [R,C]
  simp only [mul_div_assoc]
  rfl

/-- The first ordinary wavelength derivative of the projected residual is
the projected first Taylor coefficient in the same cell normalization. -/
theorem hasDerivAt_normalizedShiftedCellMoment_zero {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (F : ℝ × (P × ℝ) → ℝ) (u : ℝ → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hzero : ∀ x, F (0,x) = 0) (q : P) :
    let Z := Real.pi * p * Real.exp (b q) ^ (p-1)
    HasDerivAt
      (fun h => shiftedCellPair hp (θ q) (fun s => F (h,q,s)) (fun s => u (s+θ q)) / Z)
      (shiftedCellPair hp (θ q) (fun s => wavelengthCoefficient F 1 (q,s))
        (fun s => u (s+θ q)) / Z) 0 := by
  intro Z
  obtain ⟨R,hR,he⟩ :=
    exists_shiftedCellMoment_first_order_factor hp b θ F u hb hθ hF hu hzero
  let c := shiftedCellPair hp (θ q) (fun s => wavelengthCoefficient F 1 (q,s))
    (fun s => u (s+θ q)) / Z
  let r (h : ℝ) := R (h,q)
  have hr : DifferentiableAt ℝ r 0 :=
    ((hR.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) 0
  have hsq : HasDerivAt (fun h : ℝ => h^2) 0 0 := by
    have hp := (hasDerivAt_id (0 : ℝ)).pow 2
    change HasDerivAt (fun h : ℝ => h^2) (2 * 0 ^ (2 - 1) * 1) 0 at hp
    simpa using hp
  have ht := ((hasDerivAt_id (0 : ℝ)).mul_const c).add (hsq.mul hr.hasDerivAt)
  have hv : (fun h => shiftedCellPair hp (θ q) (fun s => F (h,q,s))
      (fun s => u (s+θ q)) / Z) = fun h => h*c + h^2*r h :=
    funext fun h => he h q
  rw [hv]
  have hs : HasDerivAt (fun h => h*c + h^2*r h) c 0 := by
    convert ht using 1 <;> first | rfl | norm_num [c]
  exact hs


end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_shiftedCellMoment_first_order_factor

#print axioms PLaplaceGenus.Wolff.hasDerivAt_normalizedShiftedCellMoment_zero
