import Proof.WolffParametricAdaptedJacobian
import Proof.WolffJointRemainderCoefficients
import Proof.WolffModulatedNormalizedResidual

noncomputable section

open Function Matrix Set
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Joint physical coefficients on the diagonal time slice of the
parametric adapted chart. -/
theorem exists_parametric_remainderCoefficientReads {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (b θ : ℝ × E → ℝ) (γ : E → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγpos : ∀ x, 0 < γ x)
    {K : Set E} (hK : IsCompact K) :
    let Q := parametricAdaptedJacobian hp b θ
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∃ f : Option (Bool × (Fin 2 × Fin 2)) → ℝ × (E × ℝ) → ℝ,
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
        (∀ i h x, Periodic (fun s => f i (h,x,s)) (period p)) ∧
        ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ K, ∀ s,
          f none (h,x,s) = (κ * γ x)⁻¹ ∧
          (∀ i j, f (some (false,(i,j))) (h,x,s) = (Q (h,x,s))ᵀ i j) ∧
          (∀ i j, f (some (true,(i,j))) (h,x,s) =
            (γ x * (Q (h,x,s)).det⁻¹) * Q (h,x,s) i j) := by
  intro Q
  let D := parametricSlowModulationJacobian b θ
  let g : ℝ × E → ℝ := γ ∘ Prod.snd
  obtain ⟨ε,hε,F,hF,hper,hread⟩ := exists_smoothPeriodic_remainderCoefficientReads
    hp hκ θ g D hθ (hγ.comp contDiff_snd) (fun z => hγpos z.2)
    (contDiff_parametricSlowModulationJacobian b θ hb hθ)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK)
  let diag (z : ℝ × (E × ℝ)) : ℝ × ((ℝ × E) × ℝ) := (z.1,(z.1,z.2.1),z.2.2)
  have hDiag : ContDiff ℝ (⊤ : ℕ∞) diag :=
    contDiff_fst.prodMk ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right ..,fun i => F i ∘ diag,
    fun i => (hF i).comp hDiag,fun i h x => hper i h (h,x),?_⟩
  intro h hh x hx s
  exact hread h ⟨hh.1,hh.2.trans (min_le_left ..)⟩ (h,x)
    ⟨⟨hh.1.le,hh.2.trans (min_le_right ..)⟩,hx⟩ s

/-- Smooth periodic read of the exact normalized residual multiplier
for wavelength-dependent slow modulations. -/
theorem exists_parametric_normalizedResidual_multiplier {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    {K : Set E} (hK : IsCompact K) :
    let κ := Real.sqrt (p-1)
    let Q := parametricAdaptedJacobian hp b θ
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∃ S : ℝ × (E × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) S ∧
        (∀ h x, Periodic (fun s => S (h,x,s)) (period p)) ∧
        ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ K,
          let Φ := euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)
          S (h,x,x 1/h) = Real.exp ((p-1) * (x 0 - Φ x 0) / h) /
            (κ * (Q (h,x,x 1/h)).det) := by
  intro κ Q
  have hκ : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  obtain ⟨ε,d,hε,hε₁,hd,hDet⟩ := exists_det_gap_parametricAdaptedJacobian hp b θ hb hθ hK
  obtain ⟨c,hc,hcRead⟩ := exists_smooth_reciprocal (mul_pos hκ hd)
  let w (z : ℝ × (E × ℝ)) := (z.1,z.2.1)
  let L (z : ℝ × (E × ℝ)) := b (w z) + Real.log (amplitude hp (z.2.2 + θ (w z)))
  let S (z : ℝ × (E × ℝ)) := Real.exp (-(p-1) * L z) * c (κ * (Q z).det)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_fst.prodMk contDiff_snd.fst
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := (hb.comp hw).add
    ((((amplitude_smooth hp).of_le le_top).comp (contDiff_snd.snd.add (hθ.comp hw))).log
      (fun z => (amplitude_pos hp _).ne'))
  have hQ := contDiff_parametricAdaptedJacobian hp b θ hb hθ
  have hQD : ContDiff ℝ (⊤ : ℕ∞) (fun z => (Q z).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((hQ 0 0).mul (hQ 1 1)).sub ((hQ 0 1).mul (hQ 1 0))
  refine ⟨ε,hε,hε₁,S,
    (Real.contDiff_exp.comp (contDiff_const.mul hL)).mul (hc.comp (contDiff_const.mul hQD)),?_,?_⟩
  · intro h x s
    have hshift : s + period p + θ (h,x) = s + θ (h,x) + period p := by ring
    have hQper : Q (h,x,s + period p) = Q (h,x,s) := periodic_parametricAdaptedJacobian hp b θ h x s
    simp only [S,L,w,hshift,amplitude_periodic hp,hQper]
  · intro h hh x hx Φ
    have hc' := hcRead (κ * (Q (h,x,x 1/h)).det) ((mul_le_mul_of_nonneg_left
      (hDet h hh x hx _) hκ.le).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _))
    have hLog : (x 0 - Φ x 0) / h = -L (h,x,x 1/h) := by
      apply Real.exp_injective
      unfold L
      rw [exp_sub_euclideanModulatedAdaptation hp hh.1.ne',Real.exp_neg,Real.exp_add,
        Real.exp_log (amplitude_pos hp _)]
      rfl
    have hExp : (p-1) * (x 0 - Φ x 0) / h = -(p-1) * L (h,x,x 1/h) := by
      rw [mul_div_assoc,hLog,mul_neg,neg_mul]
    change Real.exp (-(p-1) * L (h,x,x 1/h)) * c (κ * (Q (h,x,x 1/h)).det) = _
    rw [hc',hExp]
    rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametric_remainderCoefficientReads
#print axioms PLaplaceGenus.Wolff.exists_parametric_normalizedResidual_multiplier
