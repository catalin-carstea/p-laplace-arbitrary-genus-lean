import Proof.WolffJointProfileResidual
import Proof.WolffParametricTaylorDifference

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "X" => (P × ℝ)

/-- The residual for profiles indexed by an auxiliary parameter. Both
the parameter and the wavelength are fixed when taking profile derivatives. -/
noncomputable def parametricProfileResidual (p : ℝ) (J : E → E) (ℓ : P → Fin 2 → ℝ)
    (Y : Fin 3 → X → X) (V : ℝ × (ℝ × X) → ℝ) (z : ℝ × (ℝ × X)) : ℝ :=
  jointProfileResidual p J ℓ Y (V.curry z.1) z.2

set_option maxHeartbeats 2500000 in
theorem contDiff_parametricProfileResidual (p : ℝ) (J : E → E)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (ℓ : P → Fin 2 → ℝ)
    (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ) (Y : Fin 3 → X → X)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (V : ℝ × (ℝ × X) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContDiff ℝ (⊤ : ℕ∞) (parametricProfileResidual p J ℓ Y V) := by
  let Q := ℝ × (ℝ × X)
  let pack (z : (ℝ × ℝ) × X) : Q := (z.1.1,z.1.2,z.2)
  let unpack (z : Q) : (ℝ × ℝ) × X := ((z.1,z.2.1),z.2.2)
  have hpack : ContDiff ℝ (⊤ : ℕ∞) pack := by dsimp only [pack]; fun_prop
  have hunpack : ContDiff ℝ (⊤ : ℕ∞) unpack := by dsimp only [unpack, Q]; fun_prop
  let v (z : Q) := profileJetOf Y (fun x => V (z.1,z.2.1,x)) z.2.2
  have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
    (contDiff_joint_profileJetOf Y hY (V ∘ pack) (hV.comp hpack)).comp hunpack
  let w (z : Q) : ℝ × ((Fin 2 → ℝ) × ProfileJet) := (z.2.1,ℓ z.2.2.1,v z)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := by dsimp only [w, Q]; fun_prop
  have h := (contDiff_profileResidualJet p J hJ).comp hw
  exact h

set_option maxHeartbeats 2500000 in
/-- The actual residual preserves the order of a profile perturbation
with respect to the auxiliary parameter. -/
theorem exists_parametricProfileResidual_difference (p : ℝ) (J : E → E)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (ℓ : P → Fin 2 → ℝ)
    (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ) (Y : Fin 3 → X → X)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (V W A : ℝ × (ℝ × X) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {j : ℕ} (hj : 0 < j)
    (heq : ∀ z, W z = V z + z.1^j * A z) :
    ∃ F : ℝ × (ℝ × X) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ z, parametricProfileResidual p J ℓ Y W z -
        parametricProfileResidual p J ℓ Y V z = z.1^j * F z := by
  let Q := ℝ × (ℝ × X)
  let pack (z : (ℝ × ℝ) × X) : Q := (z.1.1,z.1.2,z.2)
  let unpack (z : Q) : (ℝ × ℝ) × X := ((z.1,z.2.1),z.2.2)
  have hpack : ContDiff ℝ (⊤ : ℕ∞) pack := by dsimp only [pack]; fun_prop
  have hunpack : ContDiff ℝ (⊤ : ℕ∞) unpack := by dsimp only [unpack, Q]; fun_prop
  let v (z : Q) := profileJetOf Y (fun x => V (z.1,z.2.1,x)) z.2.2
  let d (z : Q) := profileJetOf Y (fun x => A (z.1,z.2.1,x)) z.2.2
  have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
    (contDiff_joint_profileJetOf Y hY (V ∘ pack) (hV.comp hpack)).comp hunpack
  have hd : ContDiff ℝ (⊤ : ℕ∞) d :=
    (contDiff_joint_profileJetOf Y hY (A ∘ pack) (hA.comp hpack)).comp hunpack
  let e (z : Q × ProfileJet) : ℝ × ((Fin 2 → ℝ) × ProfileJet) := (z.1.2.1,ℓ z.1.2.2.1,z.2)
  have he : ContDiff ℝ (⊤ : ℕ∞) e := by dsimp only [e, Q]; fun_prop
  let f := (fun z : ℝ × ((Fin 2 → ℝ) × ProfileJet) =>
    profileResidualJet p J z.2.1 z.1 z.2.2) ∘ e
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f
    exact (contDiff_profileResidualJet p J hJ).comp he
  obtain ⟨F,hF,hFdiff,_⟩ := exists_parametric_scaled_correction_factor
    (P := ℝ × X) («E» := ProfileJet) f v d hf hv hd (j := j) hj
  refine ⟨F,hF,fun z => ?_⟩
  have hin : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => (z.1,z.2.1,x)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hw_eq : (fun x => W (z.1,z.2.1,x)) =
      fun x => V (z.1,z.2.1,x) + z.1^j * A (z.1,z.2.1,x) :=
    funext fun x => heq (z.1,z.2.1,x)
  change profileResidualJet p J (ℓ z.2.2.1) z.2.1
    (profileJetOf Y (fun x => W (z.1,z.2.1,x)) z.2.2) - f (z,v z) = _
  have hv₀ : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => V (z.1,z.2.1,x)) := hV.comp hin
  have ha₀ : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => A (z.1,z.2.1,x)) := hA.comp hin
  rw [hw_eq, profileJetOf_affine Y hY hv₀ ha₀]
  change f (z,v z + z.1 ^ j • d z) - f (z,v z) = _
  exact hFdiff z

/-- Joint smoothness of a wavelength coefficient in both the auxiliary
and slow parameters. -/
theorem contDiff_parametric_wavelengthCoefficient (F : ℝ × (ℝ × X) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : (ℝ × P) × ℝ =>
      wavelengthCoefficient (F.curry z.1.1) n (z.1.2,z.2)) := by
  let L (z : ℝ × ((ℝ × P) × ℝ)) : ℝ × (ℝ × X) :=
    (z.2.1.1,z.1,z.2.1.2,z.2.2)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_fst.prodMk ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)))
  exact contDiff_wavelengthCoefficient (F ∘ L) (hF.comp hL) n

/-- Extracting a Taylor coefficient in the wavelength preserves a
factor in the independent auxiliary parameter. -/
theorem parametric_wavelengthCoefficient_difference
    (F G A : ℝ × (ℝ × X) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {j : ℕ} (heq : ∀ t h x, F (t,h,x) - G (t,h,x) = t^j * A (t,h,x))
    (n : ℕ) (t : ℝ) (x : X) :
    wavelengthCoefficient (F.curry t) n x - wavelengthCoefficient (G.curry t) n x =
      t^j * wavelengthCoefficient (A.curry t) n x := by
  have hin : ContDiff ℝ (⊤ : ℕ∞) (fun h : ℝ => (t,h,x)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hle : (n : ℕ∞ω) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hF₀ : ContDiffAt ℝ n (fun h => F (t,h,x)) 0 := ((hF.comp hin).of_le hle).contDiffAt
  have hG₀ : ContDiffAt ℝ n (fun h => G (t,h,x)) 0 := ((hG.comp hin).of_le hle).contDiffAt
  have he : ((fun h => F (t,h,x)) - fun h => G (t,h,x)) = fun h => t^j * A (t,h,x) :=
    funext fun h => heq t h x
  unfold wavelengthCoefficient
  change iteratedDeriv n (fun h => F (t,h,x)) 0 / _ -
    iteratedDeriv n (fun h => G (t,h,x)) 0 / _ =
    t^j * (iteratedDeriv n (fun h => A (t,h,x)) 0 / _)
  rw [← sub_div, ← iteratedDeriv_sub hF₀ hG₀, he, iteratedDeriv_const_mul_field]
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametricProfileResidual_difference
#print axioms PLaplaceGenus.Wolff.parametric_wavelengthCoefficient_difference
