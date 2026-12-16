import ReconstructionBootstrapLimit

/-!
# Reconstruction, task 2: uniform bounds for the difference-quotient equation

The manuscript's "the coefficients `B_h` and `F_h` are uniformly `C^{0,β}`" (proof of
`prop:reg`). The coefficients of the difference-quotient equation are averages of the
derivative of the flux along the straight paths `rrPath`; they inherit a uniform bound, a uniform
Hölder bound, and (for `B_h`) a uniform ellipticity constant.

* `rb_pathIntegral_holder`: the average over the path of a bounded Lipschitz function is bounded
  and `β`-Hölder in the base point, uniformly in `h`.
* `rb_exists_coercive`: a continuous family of positive quadratic forms on a compact set is
  uniformly coercive.
* `rb_pathIntegral_coercive`: averages of uniformly coercive forms are coercive.
-/

noncomputable section

open Set Filter Metric MeasureTheory Matrix
open scoped NNReal ContDiff Topology Interval

namespace PLaplaceGenus

theorem rb_rrPath_sub (q q' e : ChartPlane) (h : ℝ) (ξ₀ ξ₁ ξ₀' ξ₁' : Covector) (t : ℝ) :
    rrPath q e h ξ₀ ξ₁ t - rrPath q' e h ξ₀' ξ₁' t =
      (q - q', (1 - t) • (ξ₀ - ξ₀') + t • (ξ₁ - ξ₁')) := by
  simp only [rrPath, Prod.mk_sub_mk, smul_sub]
  congr 1 <;> abel

theorem rb_dist_le_rpow {d D : ℝ} {β : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hβ1 : β ≤ 1) :
    d ≤ D ^ (1 - β) * d ^ β := by
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0]
    rcases eq_or_ne β 0 with hb | hb
    · simp [hb]
      linarith
    · rw [Real.zero_rpow hb, mul_zero]
  · calc d = d ^ (1 - β) * d ^ β := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ D ^ (1 - β) * d ^ β := by
          gcongr

/-- **Path averages are uniformly bounded and Hölder.** -/
theorem rb_pathIntegral_holder {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : Set (ChartPlane × Covector)} {Ψ : ChartPlane × Covector → X}
    {L : ℝ≥0} {M : ℝ} (hΨL : LipschitzOnWith L Ψ T) (hΨM : ∀ z ∈ T, ‖Ψ z‖ ≤ M)
    {S : Set ChartPlane} {v : ChartPlane → Covector} {e : ChartPlane} {h : ℝ} {K β D : ℝ≥0}
    (hβ1 : β ≤ 1) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (hpath : ∀ q ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, rrPath q e h (v q) (v (q + h • e)) t ∈ T)
    (hv0 : ∀ x ∈ S, ∀ y ∈ S, dist (v x) (v y) ≤ K * dist x y ^ (β : ℝ))
    (hv1 : ∀ x ∈ S, ∀ y ∈ S, dist (v (x + h • e)) (v (y + h • e)) ≤ K * dist x y ^ (β : ℝ)) :
    (∀ q ∈ S, ‖∫ t in (0 : ℝ)..1, Ψ (rrPath q e h (v q) (v (q + h • e)) t)‖ ≤ M) ∧
    HolderOnWith (L * (D ^ ((1 : ℝ) - β) + K)) β
      (fun q => ∫ t in (0 : ℝ)..1, Ψ (rrPath q e h (v q) (v (q + h • e)) t)) S := by
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hioc : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hint : ∀ q ∈ S, IntervalIntegrable (fun t => Ψ (rrPath q e h (v q) (v (q + h • e)) t))
      volume 0 1 := fun q hq =>
    (hΨL.continuousOn.comp (continuous_rrPath _ _ _ _ _).continuousOn fun t ht =>
      hpath q hq t (hIcc ▸ ht)).intervalIntegrable
  refine ⟨fun q hq => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (f := fun t => Ψ (rrPath q e h (v q) (v (q + h • e)) t))
      fun t ht => hΨM _ (hpath q hq t (hioc t ht))
    simpa using this
  · set d := dist x y
    have hpt : ∀ t ∈ Ι (0 : ℝ) 1, ‖Ψ (rrPath x e h (v x) (v (x + h • e)) t) -
        Ψ (rrPath y e h (v y) (v (y + h • e)) t)‖ ≤ L * (d + K * d ^ (β : ℝ)) := by
      intro t ht
      have ht' := hioc t ht
      rw [← dist_eq_norm]
      refine (hΨL.dist_le_mul _ (hpath x hx t ht') _ (hpath y hy t ht')).trans ?_
      gcongr
      rw [dist_eq_norm, rb_rrPath_sub, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [← dist_eq_norm]
        have : 0 ≤ (K : ℝ) * d ^ (β : ℝ) := by positivity
        linarith
      · have h1 : ‖(1 - t) • (v x - v y)‖ ≤ (1 - t) * (K * d ^ (β : ℝ)) := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [ht'.2])]
          gcongr
          · linarith [ht'.2]
          · rw [← dist_eq_norm]; exact hv0 x hx y hy
        have h2 : ‖t • (v (x + h • e) - v (y + h • e))‖ ≤ t * (K * d ^ (β : ℝ)) := by
          rw [norm_smul, Real.norm_of_nonneg ht'.1]
          exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hv1 x hx y hy) ht'.1
        calc _ ≤ ‖(1 - t) • (v x - v y)‖ + ‖t • (v (x + h • e) - v (y + h • e))‖ :=
              norm_add_le _ _
          _ ≤ (1 - t) * (K * d ^ (β : ℝ)) + t * (K * d ^ (β : ℝ)) := add_le_add h1 h2
          _ = K * d ^ (β : ℝ) := by ring
          _ ≤ d + K * d ^ (β : ℝ) := by linarith [dist_nonneg (x := x) (y := y)]
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint x hx) (hint y hy)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    have hdD := rb_dist_le_rpow dist_nonneg (hD x hx y hy) (β := (β : ℝ)) (by exact_mod_cast hβ1)
    simp only [sub_zero, abs_one, mul_one, NNReal.coe_mul, NNReal.coe_add,
      NNReal.coe_rpow]
    have hL : (0 : ℝ) ≤ L := L.coe_nonneg
    calc (L : ℝ) * (d + K * d ^ (β : ℝ)) ≤ L * ((D : ℝ) ^ (1 - (β : ℝ)) * d ^ (β : ℝ) +
          K * d ^ (β : ℝ)) := by gcongr
      _ = L * ((D : ℝ) ^ (1 - (β : ℝ)) + K) * d ^ (β : ℝ) := by ring

theorem rb_dotProduct_two (a b : Covector) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- **Uniform coercivity on a compact set.** -/
theorem rb_exists_coercive {T : Set (ChartPlane × Covector)} (hTk : IsCompact T)
    (hTne : T.Nonempty) {Q : ChartPlane × Covector → Covector →L[ℝ] Covector}
    (hQc : ContinuousOn Q T) (hpos : ∀ z ∈ T, ∀ η : Covector, η ≠ 0 → 0 < Q z η ⬝ᵥ η) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ T, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ Q z η ⬝ᵥ η := by
  set Kc := T ×ˢ sphere (0 : Covector) 1
  have hKc : IsCompact Kc := hTk.prod (isCompact_sphere 0 1)
  obtain ⟨z₁, hz₁⟩ := hTne
  have hs : (Pi.single 0 1 : Covector) ∈ sphere (0 : Covector) 1 := by
    simp [Pi.norm_single]
  set f : (ChartPlane × Covector) × Covector → ℝ := fun p => Q p.1 p.2 ⬝ᵥ p.2
  have hfc : ContinuousOn f Kc := by
    have hQ : ContinuousOn (fun p : (ChartPlane × Covector) × Covector => Q p.1 p.2) Kc :=
      (hQc.comp continuousOn_fst fun p (hp : p ∈ Kc) => hp.1).clm_apply continuousOn_snd
    simp only [f, rb_dotProduct_two]
    exact (((continuous_apply 0).comp_continuousOn hQ).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn).add
      (((continuous_apply 1).comp_continuousOn hQ).mul
      ((continuous_apply 1).comp continuous_snd).continuousOn)
  obtain ⟨p, hp, hmin⟩ := hKc.exists_isMinOn ⟨(z₁, (Pi.single 0 1 : Covector)), hz₁, hs⟩ hfc
  have hp2 : p.2 ≠ 0 := by
    intro h0
    have := hp.2
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this
  refine ⟨f p, hpos p.1 hp.1 p.2 hp2, fun z hz η => ?_⟩
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  · have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
    set η' := ‖η‖⁻¹ • η
    have hη' : η' ∈ sphere (0 : Covector) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hm := hmin (show (z, η') ∈ Kc from ⟨hz, hη'⟩)
    have heq : η = ‖η‖ • η' := by
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hf : Q z η ⬝ᵥ η = ‖η‖ ^ 2 * f (z, η') := by
      conv_lhs => rw [heq]
      simp only [f, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hf, mul_comm]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- **Averages of uniformly coercive forms are coercive.** -/
theorem rb_pathIntegral_coercive {T : Set (ChartPlane × Covector)}
    {Q : ChartPlane × Covector → Covector →L[ℝ] Covector} (hQc : ContinuousOn Q T)
    {lam : ℝ} (hlam : ∀ z ∈ T, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ Q z η ⬝ᵥ η)
    {γ : ℝ → ChartPlane × Covector} (hγc : Continuous γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T)
    (η : Covector) :
    lam * ‖η‖ ^ 2 ≤ (∫ t in (0 : ℝ)..1, Q (γ t)) η ⬝ᵥ η := by
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hc : ContinuousOn (fun t => Q (γ t)) (uIcc 0 1) :=
    hQc.comp hγc.continuousOn fun t ht => hγT t (hIcc ▸ ht)
  set ℓ : Covector →L[ℝ] ℝ := η 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    η 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have hℓ : ∀ X : Covector, X ⬝ᵥ η = ℓ X := fun X => by
    simp [ℓ, mul_comm]
  rw [hℓ, ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable,
    ← ContinuousLinearMap.intervalIntegral_comp_comm ℓ
      ((hc.clm_apply continuousOn_const).intervalIntegrable)]
  have hc' : ContinuousOn (fun t => ℓ (Q (γ t) η)) (uIcc 0 1) :=
    ℓ.continuous.comp_continuousOn (hc.clm_apply continuousOn_const)
  calc lam * ‖η‖ ^ 2 = ∫ _ in (0 : ℝ)..1, lam * ‖η‖ ^ 2 := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, ℓ (Q (γ t) η) :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hc'.intervalIntegrable) fun t ht => by
            rw [← hℓ]; exact hlam _ (hγT t ht) η

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_pathIntegral_holder
#print axioms PLaplaceGenus.rb_exists_coercive
#print axioms PLaplaceGenus.rb_pathIntegral_coercive
