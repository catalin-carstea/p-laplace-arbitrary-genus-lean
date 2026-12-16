import WolffSobolevMultiplier

noncomputable section

open ContinuousLinearMap MeasureTheory TauCeti TopologicalSpace Filter
open scoped ContDiff ENNReal InnerProductSpace Gradient

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

private theorem exists_sobolev_mul_value_norm_le_two {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {a : E → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x ∈ Ω, |a x| ≤ M ∧ ‖∇ a x‖ ≤ M ∧
      ∀ i : ι, ‖∇ (fun y => fderiv ℝ a y (e i)) x‖ ≤ M)
    (k : ℕ) (hk : k ≤ 2) (v : Wkp μ Ω 2 k) :
    ∃ u : Wkp μ Ω 2 k, Wkp.value k u =ᵐ[μ.restrict Ω] (fun x => a x * Wkp.value k v x) ∧
      ‖u‖ ≤ (2 + 4 * (Fintype.card ι : ℝ)) * M * ‖v‖ := by
  by_cases h : k ≤ 1
  · obtain ⟨u, hu, hN⟩ := exists_sobolev_mul_value_norm ha hM (fun x hx => (hA x hx).1)
      (fun x hx => (hA x hx).2.1) k h v
    refine ⟨u, hu, hN.trans ?_⟩
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · have he : k = 2 := by omega
    subst k
    exact exists_sobolev_mul_orderTwo_value_norm e ha hM (fun x hx => (hA x hx).1)
      (fun x hx => (hA x hx).2.1) (fun i x hx => (hA x hx).2.2 i) v

/-- The principal scalar datum retains the derivative orders of the
given forcing and the first-order drift and mass products. -/
theorem exists_principal_datum_norm
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {b : E → E} (hb : ContDiff ℝ ∞ b) {c : E → ℝ} (hc : ContDiff ℝ ∞ c)
    {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ j x, x ∈ Ω → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
      ∀ i : ι, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M)
    (hC : ∀ x ∈ Ω, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
      ∀ i : ι, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M)
    (k : ℕ) (hk : k ≤ 2) (F : Wkp μ Ω 2 k) (w : Wkp μ Ω 2 (k + 1)) :
    ∃ G : Wkp μ Ω 2 k, Wkp.value k G =ᵐ[μ.restrict Ω] (fun x =>
      Wkp.value k F x + ⟪b x, W1p.gradient (Wkp.firstOrder k w) x⟫_ℝ +
        c x * W1p.value (Wkp.firstOrder k w) x) ∧
      ‖G‖ ≤ ‖F‖ + ((Fintype.card ι : ℝ) + 1) * (2 + 4 * (Fintype.card ι : ℝ)) * M * ‖w‖ := by
  classical
  choose d hd hdN using fun j => exists_sobolev_lineDeriv_norm k w (e j)
  have hd' (j : ι) : HasWeakLineDerivOn μ Ω (W1p.value (Wkp.firstOrder k w)) (Wkp.value k (d j)) (e j) := by
    rw [Wkp.value_firstOrder]
    exact hd j
  have hb' (j : ι) : ContDiff ℝ ∞ (fun x => b x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) j).contDiff.comp hb
  choose Q hQ hQN using fun j => exists_sobolev_mul_value_norm_le_two (hb' j) hM (hB j) k hk (d j)
  obtain ⟨R, hR, hRN⟩ := exists_sobolev_mul_value_norm_le_two hc hM hC k hk (Wkp.lowerOrder k w)
  refine ⟨F + (∑ j, Q j) + R, ?_, ?_⟩
  · simp only [Wkp.value_add]
    have hGrad (j : ι) : (Wkp.value k (d j) : E → ℝ) =ᵐ[μ.restrict Ω]
        fun x => ⟪e j, W1p.gradient (Wkp.firstOrder k w) x⟫_ℝ := by
      filter_upwards [(hd' j).ae_eq ((W1p.hasWeakFDerivOn (Wkp.firstOrder k w)).hasWeakLineDerivOn (e j))]
        with x hx
      rw [hx, innerSL_apply_apply, real_inner_comm]
    have hQGrad (j : ι) : (Wkp.value k (Q j) : E → ℝ) =ᵐ[μ.restrict Ω]
        fun x => ⟪b x, e j⟫_ℝ * ⟪e j, W1p.gradient (Wkp.firstOrder k w) x⟫_ℝ := by
      filter_upwards [hQ j, hGrad j] with x hq hg
      rw [hq, hg, EuclideanSpace.inner_basisFun_real]
    filter_upwards [Lp.coeFn_add (Wkp.value k F + Wkp.value k (∑ j, Q j)) (Wkp.value k R),
      Lp.coeFn_add (Wkp.value k F) (Wkp.value k (∑ j, Q j)),
      Wkp.value_finsetSum_ae k Finset.univ Q, Filter.eventually_all.2 hQGrad, hR]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₅, ← Wkp.value_succ,
      ← Wkp.value_firstOrder k w, ← (e).sum_inner_mul_inner (b x) (W1p.gradient (Wkp.firstOrder k w) x)]
    simp only [h₄]
  · let A := (2 + 4 * (Fintype.card ι : ℝ)) * M
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hQ' (j : ι) : ‖Q j‖ ≤ A * ‖w‖ := by
      have hDj : ‖d j‖ ≤ ‖w‖ := by simpa only [(e).norm_eq_one, one_mul] using hdN j
      exact (hQN j).trans (mul_le_mul_of_nonneg_left hDj hA)
    have hR' : ‖R‖ ≤ A * ‖w‖ := hRN.trans (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le k w) hA)
    calc
      _ ≤ ‖F + (∑ j, Q j)‖ + ‖R‖ := norm_add_le _ _
      _ ≤ ‖F‖ + ‖∑ j, Q j‖ + ‖R‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖F‖ + (∑ _ : ι, A * ‖w‖) + A * ‖w‖ :=
        add_le_add (add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hQ' j)) _) hR'
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A]; ring

#print axioms exists_principal_datum_norm

end PLaplaceGenus.Wolff
