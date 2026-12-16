import WolffMollifiedErrorBound
import WolffInteriorEnergyLimit

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace Filter TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal NNReal Gradient InnerProductSpace Topology

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

private def restrictL2 (μ : Measure E) (V : Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict V) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self (s := (V : Set E)))

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_restrictL2_le (μ : Measure E) (V : Opens E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : Lp F 2 μ) :
    ‖restrictL2 μ V F z‖ ≤ ‖z‖ := by
  have hop : ‖restrictL2 μ V F‖ ≤ 1 := by
    simpa only [restrictL2, ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le («E» := F) (p := (2 : ℝ≥0∞))
        (μ := μ.restrict V) (ν := μ) (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_le_self (s := (V : Set E)))
  simpa only [one_mul] using (restrictL2 μ V F).le_of_opNorm_le hop z

omit [Fintype ι] [DecidableEq ι] in
private theorem restrictL2_ae (μ : Measure E) (V : Opens E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Lp F 2 μ) :
    restrictL2 μ V F u =ᵐ[μ.restrict V] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- An L² distributional solution with scalar and divergence data has a
canonical H¹ witness on inner balls. The gradient bound is uniform in
the solution and the data. -/
theorem exists_W1p_of_distributional_mixed_uniform
    {μ : Measure E} [IsAddHaarMeasure μ]
    {Ω V U : Opens E} {x₀ : E} {r R : ℝ}
    (hV : (V : Set E) = ball x₀ R) (hU : (U : Set E) = ball x₀ r)
    (hrR : r < R) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    {lam Lam : ℝ} (hlam : 0 < lam) (K B : ι → ι → ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix ι ι ℝ}
      (_hell : UniformlyEllipticOn (V : Set E) a lam Lam)
      (_ha : ∀ i j, ContDiff ℝ 1 (fun x => a x i j))
      (_haMeas : AEStronglyMeasurable a (μ.restrict V))
      (_hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict V))
      (_hK : ∀ i j, LipschitzWith (K i j) (fun x => a x i j))
      (_hB : ∀ i j x, ‖scalarPartial (e j) (fun y => a y i j) x‖ ≤ (B i j : ℝ))
      (u F : Lp ℝ 2 μ) (G : ι → Lp ℝ 2 μ),
      (∀ φ : 𝓓(Ω, ℝ), (∑ i, ∑ j, ∫ y, u y * scalarPartial (e j)
        (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y ∂μ) =
        (∫ y, F y * φ y ∂μ) - ∑ i, ∫ y, G i y * scalarPartial (e i) (φ : E → ℝ) y ∂μ) →
      ∃ w : W1p μ U 2, W1p.value w =ᵐ[μ.restrict U] u ∧
        ‖W1p.gradient w‖ ≤ C * (‖u‖ + ‖F‖ + ∑ i, ‖G i‖) := by
  have hUV : U ≤ V := by
    change (U : Set E) ⊆ (V : Set E)
    rw [hU, hV]
    exact ball_subset_ball hrR.le
  have hVc : IsCompact (closure (V : Set E)) := by
    rw [hV]
    exact (isBounded_ball (x := x₀) (r := R)).isCompact_closure
  obtain ⟨δ, hδ, hδΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
  obtain ⟨A, hA, hErrorAll⟩ := uniform_memLp_mollifiedMixedError_uniform (μ := μ) hδ K B
  obtain ⟨D, hD, hLimitAll⟩ := exists_W1p_of_tendsto_mixed_ball_uniform
    (I := ℕ) (μ := μ) hV hU hrR (Lam := Lam) hlam
  refine ⟨D * (A.toReal + 1), by positivity, ?_⟩
  intro a hell ha haMeas hcoeff hK hB u F G hdist
  have hError := hErrorAll ha hK hB
  have hLimit := hLimitAll haMeas hell (l := atTop)
  let φ (n : ℕ) := (ContDiffBump.shrinking hδ n : ContDiffBump (0 : E))
  let κ (n : ℕ) := (φ n).normed μ
  let uₙ (n : ℕ) := scalarMollification μ (κ n) u
  let fₙ (n : ℕ) := -scalarMollification μ (κ n) F
  let gₙ (n : ℕ) := fluxOfComponents (mollifiedMixedError μ (κ n) a u (fun i => G i))
  have hSupp (n : ℕ) (x : E) (hx : x ∈ V) :
      tsupport (fun y => κ n (x - y)) ⊆ (Ω : Set E) := by
    refine (tsupport_comp_subset_preimage (f := fun y => x - y) (κ n) (by fun_prop)).trans ?_
    intro y hy
    have hts : x - y ∈ tsupport (κ n) := hy
    rw [(φ n).tsupport_normed_eq, mem_closedBall, dist_zero_right,
      ContDiffBump.rOut_shrinking] at hts
    refine hδΩ (mem_cthickening_of_dist_le _ x δ _ (subset_closure hx) ?_)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact hts.trans (div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hCore (n : ℕ) :=
    mollified_mixedFlux (μ := μ) (Ω := Ω) (V := V) (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed ha ((Lp.memLp u).locallyIntegrable (by norm_num))
      (fun i => (Lp.memLp (G i)).locallyIntegrable (by norm_num)) hdist (hSupp n)
  have hSob (n : ℕ) : ∃ w : W1p μ V 2,
      W1p.value w =ᵐ[μ.restrict V] uₙ n ∧ W1p.gradient w =ᵐ[μ.restrict V] ∇ (uₙ n) := by
    exact W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
      ((hCore n).1.of_le (by norm_num)).contDiffOn hVc subset_closure (subset_univ _)
  choose w hw hg using hSob
  have hfin (n : ℕ) : MemLp (fₙ n) 2 μ := (memLp_scalarMollification_normed (φ n) F).1.neg
  have hgMem (n : ℕ) : MemLp (gₙ n) 2 μ := (hError u G n).1
  let fLp (n : ℕ) := (hfin n).toLp (fₙ n)
  let gLp (n : ℕ) := (hgMem n).toLp (gₙ n)
  let fV (n : ℕ) := restrictL2 μ V ℝ (fLp n)
  let gV (n : ℕ) := restrictL2 μ V E (gLp n)
  have hfAe (n : ℕ) : fV n =ᵐ[μ.restrict V] fₙ n := (restrictL2_ae μ V _).trans
    ((hfin n).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self))
  have hgAe (n : ℕ) : gV n =ᵐ[μ.restrict V] gₙ n := (restrictL2_ae μ V _).trans
    ((hgMem n).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self))
  let m (n : ℕ) := normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (φ n) μ u
  have hMAe (n : ℕ) : m n =ᵐ[μ] uₙ n := normedBumpLp_ae_eq_scalarMollification (φ n) u
  have hWV (n : ℕ) : W1p.value (w n) = restrictL2 μ V ℝ (m n) := by
    apply Lp.ext
    exact (hw n).trans (((restrictL2_ae μ V (m n)).trans
      ((hMAe n).filter_mono (ae_mono Measure.restrict_le_self))).symm)
  have hWU (n : ℕ) : W1p.value (W1p.restrictL hUV (w n)) = restrictL2 μ U ℝ (m n) := by
    apply Lp.ext
    have hAU := (W1p.value_restrictL_ae hUV (w n)).trans
      ((hw n).filter_mono (ae_mono (Measure.restrict_mono_set μ hUV)))
    exact hAU.trans (((restrictL2_ae μ U (m n)).trans
      ((hMAe n).filter_mono (ae_mono Measure.restrict_le_self))).symm)
  have hm : Tendsto m atTop (𝓝 u) :=
    tendsto_normedBumpLp (by norm_num) (ContDiffBump.tendsto_rOut_shrinking hδ) u
  have hT : Tendsto (fun n => W1p.value (W1p.restrictL hUV (w n))) atTop
      (𝓝 (restrictL2 μ U ℝ u)) := by
    simp_rw [hWU]
    exact ((restrictL2 μ U ℝ).continuous.tendsto u).comp hm
  let S := ‖u‖ + ‖F‖ + ∑ i, ‖G i‖
  let N := (A.toReal + 1) * S
  have hN : 0 ≤ N := by dsimp only [N, S]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hGS : 0 ≤ ∑ i, ‖G i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (G i)
  have hUbound : ‖u‖ ≤ N := by
    have : ‖u‖ ≤ S := by dsimp only [S]; linarith [norm_nonneg F]
    exact this.trans (le_mul_of_one_le_left hS (by linarith [A.toReal_nonneg]))
  have hFbound : ‖F‖ ≤ N := by
    have : ‖F‖ ≤ S := by dsimp only [S]; linarith [norm_nonneg u]
    exact this.trans (le_mul_of_one_le_left hS (by linarith [A.toReal_nonneg]))
  have hGbound : A.toReal * ‖u‖ + ∑ i, ‖G i‖ ≤ N := by
    dsimp only [N, S]
    nlinarith [mul_nonneg A.toReal_nonneg (norm_nonneg F),
      mul_nonneg A.toReal_nonneg hGS, norm_nonneg u, norm_nonneg F]
  have hn (n : ℕ) : ‖W1p.value (w n)‖ ≤ N ∧ ‖fV n‖ ≤ N ∧ ‖gV n‖ ≤ N := by
    have hmu : ‖m n‖ ≤ ‖u‖ := by
      have h := (memLp_scalarMollification_normed (φ n) u).2
      rw [← eLpNorm_congr_ae (hMAe n), ← Lp.eNorm_def] at h
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (by simpa only [ofReal_norm] using h)
    have hfNorm : ‖fLp n‖ ≤ ‖F‖ := by
      have ht := (memLp_scalarMollification_normed (φ n) F).2
      have he : ‖fLp n‖ₑ = eLpNorm (scalarMollification μ (κ n) F) 2 μ := by
        rw [Lp.eNorm_def, eLpNorm_congr_ae (hfin n).coeFn_toLp]
        exact eLpNorm_neg _ _ _
      rw [← he] at ht
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (by simpa only [ofReal_norm] using ht)
    have hgNorm : ‖gLp n‖ ≤ A.toReal * ‖u‖ + ∑ i, ‖G i‖ := by
      have ht := (hError u G n).2
      change eLpNorm (gₙ n) 2 μ ≤ _ at ht
      have hfinit : A * ‖u‖ₑ ≠ ⊤ := ENNReal.mul_ne_top hA.ne eNorm_ne_top
      have hfins : (∑ i, ‖G i‖ₑ) ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => eNorm_ne_top.lt_top).ne
      have hfinR : A * ‖u‖ₑ + ∑ i, ‖G i‖ₑ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hfinit, hfins⟩
      have hr := ENNReal.toReal_mono hfinR ht
      rwa [← eLpNorm_congr_ae (hgMem n).coeFn_toLp, ← Lp.eNorm_def,
        ENNReal.toReal_add hfinit hfins, ENNReal.toReal_mul,
        ENNReal.toReal_sum (fun i _ => by finiteness), toReal_eNorm] at hr
    exact ⟨(congrArg norm (hWV n)).trans_le ((norm_restrictL2_le μ V _).trans (hmu.trans hUbound)),
      (norm_restrictL2_le μ V _).trans (hfNorm.trans hFbound),
      (norm_restrictL2_le μ V _).trans (hgNorm.trans hGbound)⟩
  have hWeak (n : ℕ) (z : W1p0 μ V 2) :
      energyFormH1 a 0 0 (w n) z.val =
        (∫ x in V, fV n x * W1p.value z.val x ∂μ) -
          ∫ x in V, ⟪gV n x, W1p.gradient z.val x⟫_ℝ ∂μ := by
    have hEq := energyFormH1_eq_mixed_of_classical hcoeff (w n) (hg n)
      ((hfin n).mono_measure Measure.restrict_le_self)
      ((hgMem n).mono_measure Measure.restrict_le_self)
      (hCore n).2.1 (by simpa only [fₙ, Pi.neg_apply, neg_neg] using (hCore n).2.2) z
    refine hEq.trans ?_
    congr 1
    · exact integral_congr_ae ((hfAe n).symm.mono fun x hx =>
        congrArg (fun v => v * W1p.value z.val x) hx)
    · exact integral_congr_ae ((hgAe n).symm.mono fun x hx =>
        congrArg (fun v => ⟪v, W1p.gradient z.val x⟫_ℝ) hx)
  obtain ⟨v, hv, hgrad⟩ := hLimit w (restrictL2 μ U ℝ u) hN fV gV hT
    (Eventually.of_forall fun n => ⟨(hn n).1, (hn n).2.1, (hn n).2.2, hWeak n⟩)
  refine ⟨v, ?_, by simpa only [N, S, mul_assoc] using hgrad⟩
  rw [hv]
  exact restrictL2_ae μ U u

theorem exists_W1p_of_distributional_mixed
    {μ : Measure E} [IsAddHaarMeasure μ]
    {Ω V U : Opens E} {x₀ : E} {r R : ℝ}
    (hV : (V : Set E) = ball x₀ R) (hU : (U : Set E) = ball x₀ r)
    (hrR : r < R) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    {a : E → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (V : Set E) a lam Lam)
    (ha : ∀ i j, ContDiff ℝ 1 (fun x => a x i j))
    (haMeas : AEStronglyMeasurable a (μ.restrict V))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict V))
    (K B : ι → ι → ℝ≥0) (hK : ∀ i j, LipschitzWith (K i j) (fun x => a x i j))
    (hB : ∀ i j x, ‖scalarPartial (e j) (fun y => a y i j) x‖ ≤ (B i j : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u F : Lp ℝ 2 μ) (G : ι → Lp ℝ 2 μ),
      (∀ φ : 𝓓(Ω, ℝ), (∑ i, ∑ j, ∫ y, u y * scalarPartial (e j)
        (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y ∂μ) =
        (∫ y, F y * φ y ∂μ) - ∑ i, ∫ y, G i y * scalarPartial (e i) (φ : E → ℝ) y ∂μ) →
      ∃ w : W1p μ U 2, W1p.value w =ᵐ[μ.restrict U] u ∧
        ‖W1p.gradient w‖ ≤ C * (‖u‖ + ‖F‖ + ∑ i, ‖G i‖) := by
  obtain ⟨C, hC, hEst⟩ := exists_W1p_of_distributional_mixed_uniform (μ := μ) hV hU hrR hVΩ
    (Lam := Lam) hell.pos K B
  exact ⟨C, hC, hEst hell ha haMeas hcoeff hK hB⟩

#print axioms exists_W1p_of_distributional_mixed_uniform
#print axioms exists_W1p_of_distributional_mixed

end PLaplaceGenus.Wolff
