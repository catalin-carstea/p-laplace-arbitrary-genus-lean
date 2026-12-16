import Proof.WolffParametricRecursion

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "X" => (P × ℝ)

set_option maxHeartbeats 2500000 in
/-- The complementary recursion preserves the order of simultaneous
perturbations to its free modulation fields. -/
theorem exists_parametricComplementaryProfile_difference {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 3 → X → X) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hYper : ∀ i q, Periodic (fun s => Y i (q,s)) (period p))
    (b θ u v : ℝ × P → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (n : ℕ) {j : ℕ} (hj : 0 < j) :
    let b' (q : ℝ × P) := b q + q.1^j * u q
    let θ' (q : ℝ × P) := θ q + q.1^j * v q
    ∃ W : ℝ × (ℝ × X) → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ z,
      parametricComplementaryProfile hp J ℓ Y b' θ' n z -
        parametricComplementaryProfile hp J ℓ Y b θ n z = z.1^j * W z := by
  intro b' θ'
  have hb' : ContDiff ℝ (⊤ : ℕ∞) b' := hb.add ((contDiff_fst.pow j).mul hu)
  have hθ' : ContDiff ℝ (⊤ : ℕ∞) θ' := hθ.add ((contDiff_fst.pow j).mul hv)
  let L (z : ℝ × (ℝ × X)) : (ℝ × P) × ℝ := ((z.1,z.2.2.1),z.2.2.2)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  induction n with
  | zero =>
    obtain ⟨R,hR,he⟩ := exists_modulatedLeadingProfile_parametric_difference hp b θ u v hb hθ hu hv hj
    let U (z : ℝ × (ℝ × X)) := (z.1,z.2.2)
    have hU : ContDiff ℝ (⊤ : ℕ∞) U := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    exact ⟨R ∘ U, hR.comp hU, fun z => he z.1 z.2.2.1 z.2.2.2⟩
  | succ n ih =>
    let V := parametricComplementaryProfile hp J ℓ Y b θ n
    let V' := parametricComplementaryProfile hp J ℓ Y b' θ' n
    have hV := parametricComplementaryProfile_regular hp J hJ ℓ hℓ Y hY hYper b θ hb hθ n
    have hV' := parametricComplementaryProfile_regular hp J hJ ℓ hℓ Y hY hYper b' θ' hb' hθ' n
    obtain ⟨A,hA,heA⟩ := ih
    obtain ⟨B,hB,heB⟩ := exists_parametricProfileResidual_difference p J hJ ℓ hℓ Y hY V V' A
      hV.1 hA hj (fun z => by
        have h := heA z
        change V' z - V z = _ at h
        linarith)
    let U := parametricProfileResidual p J ℓ Y V
    let U' := parametricProfileResidual p J ℓ Y V'
    let coeff (F : ℝ × (ℝ × X) → ℝ) (z : (ℝ × P) × ℝ) :=
      wavelengthCoefficient (F.curry z.1.1) (n + 1) (z.1.2,z.2)
    have hU := contDiff_parametricProfileResidual p J hJ ℓ hℓ Y hY V hV.1
    have hU' := contDiff_parametricProfileResidual p J hJ ℓ hℓ Y hY V' hV'.1
    have hFp (z : ℝ × P) : Periodic (fun s => coeff U (z,s)) (period p) :=
      wavelengthCoefficient_periodic _ (jointProfileResidual_periodic p (period p) J ℓ Y hYper
        (V.curry z.1) (hV.2 z.1)) (n+1) z.2
    have hF'p (z : ℝ × P) : Periodic (fun s => coeff U' (z,s)) (period p) :=
      wavelengthCoefficient_periodic _ (jointProfileResidual_periodic p (period p) J ℓ Y hYper
        (V'.curry z.1) (hV'.2 z.1)) (n+1) z.2
    have heF (q : ℝ × P) (s : ℝ) :
        coeff U' (q,s) - coeff U (q,s) = q.1^j * coeff B (q,s) :=
      parametric_wavelengthCoefficient_difference U' U B hU' hU
        (fun t h z => heB (t,h,z)) (n+1) q.1 (q.2,s)
    obtain ⟨R,hR,heR⟩ := exists_scaledJointCellCorrector_parametric_difference hp b θ u v
      hb hθ hu hv (coeff U') (coeff U) (coeff B)
      (contDiff_parametric_wavelengthCoefficient U' hU' (n+1))
      (contDiff_parametric_wavelengthCoefficient U hU (n+1))
      (contDiff_parametric_wavelengthCoefficient B hB (n+1)) hF'p hFp hj heF
    let W (z : ℝ × (ℝ × X)) := A z + z.2.1^(n+1) * R (L z)
    have hW : ContDiff ℝ (⊤ : ℕ∞) W :=
      hA.add (((contDiff_fst.comp contDiff_snd).pow (n+1)).mul (hR.comp hL))
    refine ⟨W,hW,fun z => ?_⟩
    change V' z + z.2.1^(n+1) * scaledJointCellCorrector hp b' θ' (coeff U') (L z) -
      (V z + z.2.1^(n+1) * scaledJointCellCorrector hp b θ (coeff U) (L z)) = _
    have h₁ : V' z - V z = z.1^j * A z := heA z
    have h₂ : scaledJointCellCorrector hp b' θ' (coeff U') (L z) -
        scaledJointCellCorrector hp b θ (coeff U) (L z) = z.1^j * R (L z) :=
      heR (L z).1 (L z).2
    dsimp only [W]
    linear_combination h₁ + z.2.1^(n+1) * h₂

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametricComplementaryProfile_difference
