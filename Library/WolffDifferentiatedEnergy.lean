import WolffSobolevDerivNorm
import WolffSobolevMultiplier
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.HigherOrder

noncomputable section

open ContinuousLinearMap MeasureTheory TauCeti TauCeti.PDE TopologicalSpace Set Filter
open scoped ContDiff Distributions Gradient InnerProductSpace ENNReal

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

private theorem norm_firstOrder_le {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} :
    ∀ (k : ℕ) (u : Wkp μ Ω 2 (k + 1)), ‖Wkp.firstOrder k u‖ ≤ ‖u‖
  | 0, u => by rw [Wkp.firstOrder_zero]; exact le_rfl
  | k + 1, u => by
    rw [Wkp.firstOrder_succ]
    exact (norm_firstOrder_le k _).trans (Wkp.norm_lowerOrder_le (k + 1) u)

/-- Differentiate the principal weak equation once, retaining a norm
bound on the differentiated scalar forcing in orders zero and one. -/
theorem exists_differentiated_energy_norm
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {a : E → Matrix ι ι ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    (k : ℕ) (hk : k ≤ 1) (t : E) {M : ℝ} (hM : 0 ≤ M)
    (hJets : ∀ (i j : ι), let p (x : E) := fderiv ℝ (fun y => a y i j) x t
      let q (x : E) := fderiv ℝ p x (e i)
      ∀ x ∈ Ω, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |q x| ≤ M ∧ ‖∇ q x‖ ≤ M)
    (F : Wkp μ Ω 2 (k + 1)) (w : Wkp μ Ω 2 (k + 2))
    (u : W1p μ Ω 2) (hwu : Wkp.value (k + 2) w = W1p.value u)
    (hu : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 u v.val =
      ∫ x in Ω, Wkp.value (k + 1) F x * W1p.value v.val x ∂μ) :
    ∃ (d : W1p μ Ω 2) (G : Wkp μ Ω 2 k),
      HasWeakLineDerivOn μ Ω (W1p.value u) (W1p.value d) t ∧
      ‖d‖ ≤ ‖t‖ * ‖w‖ ∧ ‖G‖ ≤ ‖t‖ * ‖F‖ + 4 * (Fintype.card ι : ℝ) ^ 2 * M * ‖w‖ ∧
      ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 d v.val =
        ∫ x in Ω, Wkp.value k G x * W1p.value v.val x ∂μ := by
  choose D hD hDN using fun j => exists_sobolev_lineDeriv_norm (k + 1) w (e j)
  choose DD hDD hDDN using fun i j => exists_sobolev_lineDeriv_norm k (D j) (e i)
  obtain ⟨Dt, hDt, hDtN⟩ := exists_sobolev_lineDeriv_norm (k + 1) w t
  obtain ⟨Ft, hFt, hFtN⟩ := exists_sobolev_lineDeriv_norm k F t
  rw [hwu] at hD hDt
  have hD' (j : ι) : HasWeakLineDerivOn μ Ω (W1p.value u)
      (W1p.value (Wkp.firstOrder k (D j))) (e j) := by
    rw [Wkp.value_firstOrder]
    exact hD j
  let P (i j : ι) (x : E) := fderiv ℝ (fun y => a y i j) x t
  let Q (i j : ι) (x : E) := fderiv ℝ (P i j) x (e i)
  have hP (i j : ι) : ContDiff ℝ ∞ (P i j) :=
    ((ha i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hQ (i j : ι) : ContDiff ℝ ∞ (Q i j) :=
    ((hP i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose M₁ hM₁ hM₁N using fun i j => exists_sobolev_mul_value_norm (hQ i j) hM
    (fun x hx => (hJets i j x hx).2.2.1) (fun x hx => (hJets i j x hx).2.2.2) k hk
    (Wkp.lowerOrder k (D j))
  choose M₂ hM₂ hM₂N using fun i j => exists_sobolev_mul_value_norm (hP i j) hM
    (fun x hx => (hJets i j x hx).1) (fun x hx => (hJets i j x hx).2.1) k hk (DD i j)
  let d := Wkp.firstOrder k Dt
  let G := Ft + ∑ i, ∑ j, (M₁ i j + M₂ i j)
  have hd : HasWeakLineDerivOn μ Ω (W1p.value u) (W1p.value d) t := by
    change HasWeakLineDerivOn μ Ω _ (W1p.value (Wkp.firstOrder k Dt)) t
    rw [Wkp.value_firstOrder]
    exact hDt
  have hDN' (j : ι) : ‖D j‖ ≤ ‖w‖ := by
    simpa only [(e).norm_eq_one, one_mul] using hDN j
  have hDDN' (i j : ι) : ‖DD i j‖ ≤ ‖w‖ :=
    (by simpa only [(e).norm_eq_one, one_mul] using hDDN i j : ‖DD i j‖ ≤ ‖D j‖).trans (hDN' j)
  have hTerm (i j : ι) : ‖M₁ i j + M₂ i j‖ ≤ 4 * M * ‖w‖ := by
    have hL := (Wkp.norm_lowerOrder_le k (D j)).trans (hDN' j)
    have hA := (hM₁N i j).trans (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * M))
    have hB := (hM₂N i j).trans (mul_le_mul_of_nonneg_left (hDDN' i j) (by positivity : 0 ≤ 2 * M))
    exact (norm_add_le _ _).trans (by linarith)
  have hGN : ‖G‖ ≤ ‖t‖ * ‖F‖ + 4 * (Fintype.card ι : ℝ) ^ 2 * M * ‖w‖ := by
    calc
      _ ≤ ‖Ft‖ + ‖∑ i, ∑ j, (M₁ i j + M₂ i j)‖ := norm_add_le _ _
      _ ≤ ‖t‖ * ‖F‖ + ∑ i : ι, ∑ j : ι, 4 * M * ‖w‖ := by
        refine add_le_add hFtN ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hTerm i j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine ⟨d, G, hd, (norm_firstOrder_le k Dt).trans hDtN, hGN, ?_⟩
  have haΩ : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω := fun i j => (ha i j).contDiffOn
  have hut := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff _ u).1 hu
  refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff _ d).2 fun φ => ?_
  change energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ μ Ω 2 φ) = _
  rw [energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn haΩ hut hd hD' hFt φ]
  refine integral_congr_ae ?_
  have hu₁ : ∀ᵐ x ∂μ.restrict Ω, ∀ i j, Wkp.value k (M₁ i j) x =
      Q i j x * ⟪W1p.gradient u x, e j⟫_ℝ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    filter_upwards [hM₁ i j, (hD j).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e j))]
      with x h₁ h₂
    rw [h₁, ← Wkp.value_succ, h₂, innerSL_apply_apply]
  have hu₂ : ∀ᵐ x ∂μ.restrict Ω, ∀ i j, Wkp.value k (M₂ i j) x =
      P i j x * ⟪W1p.gradient (Wkp.firstOrder k (D j)) x, e i⟫_ℝ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder k (D j))).hasWeakLineDerivOn (e i)
    rw [Wkp.value_firstOrder] at h
    filter_upwards [hM₂ i j, (hDD i j).ae_eq h] with x h₁ h₂
    rw [h₁, h₂, innerSL_apply_apply]
  filter_upwards [Wkp.ae_value_add_sum_eq Ft Finset.univ Finset.univ M₁ M₂
    (hu₁.mono fun x h i _ j _ => h i j) (hu₂.mono fun x h i _ j _ => h i j)] with x hx
  change _ = (Wkp.value k (Ft + ∑ i, ∑ j, (M₁ i j + M₂ i j)) x) * φ x
  rw [hx]

#print axioms exists_differentiated_energy_norm

end PLaplaceGenus.Wolff
