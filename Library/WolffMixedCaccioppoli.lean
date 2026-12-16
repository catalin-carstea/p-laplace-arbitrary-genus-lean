import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Caccioppoli.Basic
import TauCeti.MeasureTheory.Function.L2Space

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
  {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

-- The pointwise divergence-data estimate is from Tau Ceti's Caccioppoli.Divergence.
private theorem two_div_mul_neg_inner_le (hlam : 0 < lam) (z w : ℝ)
    (f g q : EuclideanSpace ℝ ι) :
    2 / lam * -⟪f, z • (z • g + w • q) + (z * w) • q⟫_ℝ ≤
      1 / 2 * (z ^ 2 * ‖g‖ ^ 2) + ‖q‖ ^ 2 * w ^ 2 + 6 / lam ^ 2 * (z ^ 2 * ‖f‖ ^ 2) := by
  have hexp : ⟪f, z • (z • g + w • q) + (z * w) • q⟫_ℝ =
      z ^ 2 * ⟪f, g⟫_ℝ + 2 * (z * w) * ⟪f, q⟫_ℝ := by
    simp only [inner_add_right, inner_smul_right]
    ring
  -- Write `‖f‖ = λ s`.
  set s := ‖f‖ / lam
  have hf : ‖f‖ = lam * s := by
    simp only [s]
    field_simp
  have hA : -⟪f, g⟫_ℝ ≤ lam * s * ‖g‖ :=
    hf ▸ (neg_le_abs _).trans (abs_real_inner_le_norm f g)
  have hB : -(z * w * ⟪f, q⟫_ℝ) ≤ |z| * |w| * (lam * s * ‖q‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, ← hf]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm f q) (by positivity)
  have hrhs : 6 / lam ^ 2 * (z ^ 2 * ‖f‖ ^ 2) = 6 * z ^ 2 * s ^ 2 := by
    rw [hf]
    field_simp
  rw [hexp, hrhs]
  have hz : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  have hw : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
  have hlhs : 2 / lam * -(z ^ 2 * ⟪f, g⟫_ℝ + 2 * (z * w) * ⟪f, q⟫_ℝ) ≤
      2 * z ^ 2 * s * ‖g‖ + 4 * |z| * |w| * s * ‖q‖ := by
    calc 2 / lam * -(z ^ 2 * ⟪f, g⟫_ℝ + 2 * (z * w) * ⟪f, q⟫_ℝ)
        = 2 / lam * (z ^ 2 * -⟪f, g⟫_ℝ + 2 * -(z * w * ⟪f, q⟫_ℝ)) := by ring
      _ ≤ 2 / lam * (z ^ 2 * (lam * s * ‖g‖) + 2 * (|z| * |w| * (lam * s * ‖q‖))) := by
          gcongr
      _ = 2 * z ^ 2 * s * ‖g‖ + 4 * |z| * |w| * s * ‖q‖ := by
          field_simp
          ring
  refine hlhs.trans ?_
  nlinarith [sq_nonneg (z * (‖g‖ - 2 * s)), sq_nonneg (|w| * ‖q‖ - 2 * |z| * s)]

variable [DecidableEq ι]

set_option maxHeartbeats 1600000 in
/-- Caccioppoli's estimate for simultaneous scalar and divergence data. -/
theorem setIntegral_sq_mul_norm_gradient_sq_le_mixed
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hF : MemLp F 2 (mu.restrict Omega))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu ≤
      2 * ((2 * Lam / lam) ^ 2 + 1) * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2 ∂mu
        + ∫ x in Omega, ψ x ^ 2 * ((2 / lam) * (f x ^ 2 + W1p.value u x ^ 2)
            + (12 / lam ^ 2) * ‖F x‖ ^ 2) ∂mu := by
  obtain ⟨v, hvalue, hgradv, hstep⟩ :=
    h.exists_setIntegral_sq_mul_norm_gradient_sq_le_energyFormH1 ha u hψ hcpt hts
  let G : EuclideanSpace ℝ ι → ℝ := fun x => -⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ
  let J : EuclideanSpace ℝ ι → ℝ := fun x => f x * W1p.value (v : W1p mu Omega 2) x
  have hG : Integrable G (mu.restrict Omega) :=
    (hF.integrable_inner (Lp.memLp (W1p.gradient (v : W1p mu Omega 2)))).neg
  have hJ : Integrable J (mu.restrict Omega) :=
    hf.integrable_mul (Lp.memLp (W1p.value (v : W1p mu Omega 2)))
  have heq : energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      (∫ x in Omega, J x ∂mu) + ∫ x in Omega, G x ∂mu := by
    rw [hu v, integral_neg]
    rfl
  obtain ⟨M, -, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hψ2 : AEStronglyMeasurable (fun x => ψ x ^ 2) (mu.restrict Omega) :=
    (hψ.continuous.pow 2).aestronglyMeasurable
  have hψ2M : ∀ᵐ x ∂mu.restrict Omega, ‖ψ x ^ 2‖ ≤ M ^ 2 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hψM x) 2
  have hI1 : Integrable (fun x => ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) (mu.restrict Omega) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient u)).aestronglyMeasurable).1
      (Lp.memLp (W1p.gradient u))).bdd_mul hψ2 hψ2M
  have hI2 : Integrable (fun x => ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).integrable_sq.bdd_mul
      ((ContDiff.continuous_gradient hψ (by simp)).norm.pow 2).aestronglyMeasurable (c := M ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow, abs_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgradM x) 2)
  let g : EuclideanSpace ℝ ι → ℝ := fun x =>
    (2 / lam) * (f x ^ 2 + W1p.value u x ^ 2) + (12 / lam ^ 2) * ‖F x‖ ^ 2
  have hg : Integrable g (mu.restrict Omega) :=
    ((hf.integrable_sq.add (Lp.memLp (W1p.value u)).integrable_sq).const_mul _).add
      (hF.norm.integrable_sq.const_mul _)
  have hI3 : Integrable (fun x => ψ x ^ 2 * g x) (mu.restrict Omega) := hg.bdd_mul hψ2 hψ2M
  have hforce : ∫ x in Omega, (2 / lam) * (J x + G x) ∂mu ≤
      ∫ x in Omega, (1 / 2 * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2)
        + ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2 + 1 / 2 * (ψ x ^ 2 * g x)) ∂mu := by
    refine integral_mono_ae ((hJ.add hG).const_mul _)
      (((hI1.const_mul _).add hI2).add (hI3.const_mul _)) ?_
    filter_upwards [hgradv, hvalue] with x hxg hxv
    have hD := two_div_mul_neg_inner_le h.pos (ψ x) (W1p.value u x) (F x)
      (W1p.gradient u x) (∇ ψ x)
    have hS : 2 / lam * J x ≤ 1 / 2 * (ψ x ^ 2 * ((2 / lam) * (f x ^ 2 + W1p.value u x ^ 2))) := by
      rw [show J x = f x * (ψ x ^ 2 * W1p.value u x) by dsimp only [J]; rw [hxv]]
      have h0 : 2 * (f x * W1p.value u x) ≤ f x ^ 2 + W1p.value u x ^ 2 := by
        nlinarith [sq_nonneg (f x - W1p.value u x)]
      calc
        _ = (ψ x ^ 2 / lam) * (2 * (f x * W1p.value u x)) := by ring
        _ ≤ (ψ x ^ 2 / lam) * (f x ^ 2 + W1p.value u x ^ 2) :=
          mul_le_mul_of_nonneg_left h0 (by positivity [h.pos])
        _ = _ := by ring
    have hGx : G x = -⟪F x, ψ x • (ψ x • W1p.gradient u x +
        W1p.value u x • ∇ ψ x) + (ψ x * W1p.value u x) • ∇ ψ x⟫_ℝ := by
      dsimp only [G]
      rw [hxg]
    rw [← hGx] at hD
    dsimp only [g]
    rw [mul_add]
    exact (add_le_add hS hD).trans_eq (by ring)
  rw [integral_const_mul, integral_add hJ hG, integral_add _ (hI3.const_mul _),
    integral_add (hI1.const_mul _) hI2, integral_const_mul, integral_const_mul] at hforce
  · rw [heq] at hstep
    dsimp only [g] at hforce
    linear_combination 2 * hstep + 2 * hforce
  · exact (hI1.const_mul _).add hI2

/-- The interior mixed-data energy estimate in nested balls. -/
theorem exists_setIntegral_ball_gradient_sq_le_mixed_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {lam Lam : ℝ} {u : W1p mu Omega 2}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {x₀ : EuclideanSpace ℝ ι} {r R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f 2 (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u v.val =
        (∫ x in Omega, f x * W1p.value v.val x ∂mu) -
          ∫ x in Omega, ⟪F x, W1p.gradient v.val x⟫_ℝ ∂mu) →
      r < R → Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      (∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ 2 ∂mu) ≤
        2 * ((2 * Lam / lam) ^ 2 + 1) * (C / (R - r)) ^ 2 *
          (∫ x in Metric.ball x₀ R, W1p.value u x ^ 2 ∂mu) +
        ∫ x in Metric.ball x₀ R, (2 / lam) * (f x ^ 2 + W1p.value u x ^ 2) +
          (12 / lam ^ 2) * ‖F x‖ ^ 2 ∂mu := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_ball_norm_gradient_sq_le_add_setIntegral_of_cutoff
    (ι := ι)
  refine ⟨C, hC0, ?_⟩
  intro mu _ Omega a lam Lam u f F x₀ r R h ha hf hF hu hrR hball
  have hlam := h.pos
  let g (x : EuclideanSpace ℝ ι) :=
    (2 / lam) * (f x ^ 2 + W1p.value u x ^ 2) + (12 / lam ^ 2) * ‖F x‖ ^ 2
  have hg : Integrable g (mu.restrict Omega) :=
    ((hf.integrable_sq.add (Lp.memLp (W1p.value u)).integrable_sq).const_mul _).add
      (hF.norm.integrable_sq.const_mul _)
  exact hC u (A := 2 * ((2 * Lam / lam) ^ 2 + 1)) (g := g)
    (by positivity) hg (Filter.Eventually.of_forall fun x => by dsimp [g]; positivity)
    hrR hball (fun ψ hψ hcpt hts =>
      setIntegral_sq_mul_norm_gradient_sq_le_mixed h ha hF hf hu hψ hcpt hts)

#print axioms setIntegral_sq_mul_norm_gradient_sq_le_mixed
theorem exists_setIntegral_ball_gradient_sq_le_mixed :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : W1p mu Omega 2}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {x₀ : EuclideanSpace ℝ ι} {r R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f 2 (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u v.val =
        (∫ x in Omega, f x * W1p.value v.val x ∂mu) -
          ∫ x in Omega, ⟪F x, W1p.gradient v.val x⟫_ℝ ∂mu) →
      r < R → Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      (∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ 2 ∂mu) ≤
        2 * ((2 * Lam / lam) ^ 2 + 1) * (C / (R - r)) ^ 2 *
          (∫ x in Metric.ball x₀ R, W1p.value u x ^ 2 ∂mu) +
        ∫ x in Metric.ball x₀ R, (2 / lam) * (f x ^ 2 + W1p.value u x ^ 2) +
          (12 / lam ^ 2) * ‖F x‖ ^ 2 ∂mu := by
  obtain ⟨C, hC, hEst⟩ := exists_setIntegral_ball_gradient_sq_le_mixed_uniform (ι := ι)
  exact ⟨C, hC, hEst (mu := mu) (Omega := Omega) (a := a) (lam := lam) (Lam := Lam)⟩

#print axioms exists_setIntegral_ball_gradient_sq_le_mixed_uniform
#print axioms exists_setIntegral_ball_gradient_sq_le_mixed

end PLaplaceGenus.Wolff
