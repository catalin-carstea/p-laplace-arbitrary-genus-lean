import ReconstructionStreamHolder
import ReconstructionStreamHolderDeGiorgi
import ReconstructionSchauderG1Coefficients

/-!
# The interior De Giorgi–Nash premise for Lipschitz weak solutions

`ReconstructionDeGiorgiDivergencePremise` is proved from De Giorgi's oscillation estimate with a
bounded divergence right-hand side (`rsh_div_osc`, `ReconstructionStreamHolderDeGiorgi`): on each
ball `B(x, R)` with `x ∈ K` the Lipschitz function `u` is read as an element of `H¹(B(x, R))`
(`rsh_w1p_of_lipschitz`), the weak equation becomes Tau Ceti's
`a(u, φ) = ∫ ⟪-F, ∇φ⟫` (`rsh_energy_eq`), and the oscillation estimate on `B(x, 2 |x - y|)`
bounds `|u x - u y|` for `|x - y| < R/4`; larger distances use `|u| ≤ M`.
-/

noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace Matrix
open scoped NNReal ENNReal ContDiff Topology Distributions Gradient InnerProductSpace

namespace PLaplaceGenus

open TauCeti TauCeti.PDE

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- An almost-everywhere interval bound of a continuous function on an open set holds
everywhere on it. -/
theorem rsh_mem_Icc_of_ae {U : Set ChartPlane} (hU : IsOpen U) {f : ChartPlane → ℝ}
    (hf : ContinuousOn f U) {a b : ℝ} (h : ∀ᵐ z ∂volume.restrict U, f z ∈ Icc a b) :
    ∀ z ∈ U, f z ∈ Icc a b := by
  intro z hz
  by_contra hne
  set V := U ∩ f ⁻¹' (Icc a b)ᶜ
  have hV : IsOpen V := hf.isOpen_inter_preimage hU isClosed_Icc.isOpen_compl
  have hVpos : 0 < volume V := hV.measure_pos volume ⟨z, hz, hne⟩
  have h0 : volume.restrict U {z | f z ∉ Icc a b} = 0 := by
    rw [← ae_iff]; exact h
  have hle : volume V ≤ volume.restrict U {z | f z ∉ Icc a b} := by
    rw [Measure.restrict_apply' hU.measurableSet]
    exact measure_mono fun w hw => ⟨hw.2, hw.1⟩
  rw [h0] at hle
  exact absurd hVpos (not_lt.2 hle)

theorem rsh_chartDifferential_measurable (u : ChartPlane → ℝ) :
    Measurable (chartDifferential u) :=
  Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ u (e i)

theorem rsh_norm_vec_chartDifferential (u : ChartPlane → ℝ) (q : ChartPlane) :
    ‖rsVec (chartDifferential u q)‖ = ‖fderiv ℝ u q‖ := by
  rw [rb_fderiv_eq_rbLin, rbLin_eq_innerSL, innerSL_apply_norm]

/-- The `H¹` reading of a bounded Lipschitz function. -/
theorem rsh_w1p_of_lipschitz {B : Opens ChartPlane} (hB : volume (B : Set ChartPlane) ≠ ⊤)
    {u : ChartPlane → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L u B) {M : ℝ}
    (hM : ∀ x ∈ (B : Set ChartPlane), |u x| ≤ M) :
    ∃ U : W1p volume B 2, W1p.value U =ᵐ[volume.restrict B] u ∧
      W1p.gradient U =ᵐ[volume.restrict B] fun q => rsVec (chartDifferential u q) := by
  have : IsFiniteMeasure (volume.restrict (B : Set ChartPlane)) := isFiniteMeasure_restrict.2 hB
  have hm := B.isOpen.measurableSet
  have hLL : LocallyLipschitzOn (B : Set ChartPlane) u := fun x _ =>
    ⟨L, B, self_mem_nhdsWithin, hL⟩
  have hder : HasWeakFDerivOn volume B u (fderiv ℝ u) := hLL.hasWeakFDerivOn_fderiv
  have hwL : MemLp u 2 (volume.restrict (B : Set ChartPlane)) :=
    MemLp.of_bound (hL.continuousOn.aestronglyMeasurable hm) M
      ((ae_restrict_iff' hm).2 (Eventually.of_forall fun q hq => by
        rw [Real.norm_eq_abs]; exact hM q hq))
  have hgL : MemLp (fun q => rsVec (chartDifferential u q)) 2
      (volume.restrict (B : Set ChartPlane)) :=
    MemLp.of_bound ((rs_continuous_vec.measurable.comp
      (rsh_chartDifferential_measurable u)).aestronglyMeasurable) L
      ((ae_restrict_iff' hm).2 (Eventually.of_forall fun q hq => by
        rw [rsh_norm_vec_chartDifferential]
        exact norm_fderiv_le_of_lipschitzOn ℝ (B.isOpen.mem_nhds hq) hL))
  have hder' : HasWeakFDerivOn volume B (hwL.toLp u)
      (fun x => innerSL ℝ ((hgL.toLp _ : ChartPlane → ChartPlane) x)) := by
    refine (hder.congr_ae hwL.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgL.coeFn_toLp] with x hx
    rw [hx, rb_fderiv_eq_rbLin, rbLin_eq_innerSL]
  exact ⟨W1p.mk _ _ hder', by simpa using hwL.coeFn_toLp, by simpa using hgL.coeFn_toLp⟩

set_option maxHeartbeats 1600000 in
/-- **The weak equation in Tau Ceti's form** on a ball `B ⊆ Ω`. -/
theorem rsh_energy_eq {Ω : Set ChartPlane} {B : Opens ChartPlane}
    (hBΩ : (B : Set ChartPlane) ⊆ Ω) (hB : volume (B : Set ChartPlane) ≠ ⊤)
    {A : ChartPlane → Covector →L[ℝ] Covector} {F : ChartPlane → Covector}
    {u : ChartPlane → ℝ} {Lam M : ℝ} {L : ℝ≥0}
    (hA : AEStronglyMeasurable A (volume.restrict Ω)) (hAb : ∀ x ∈ Ω, ‖A x‖ ≤ Lam)
    (hF : AEStronglyMeasurable F (volume.restrict Ω)) (hFb : ∀ x ∈ Ω, ‖F x‖ ≤ M)
    (hL : LipschitzOnWith L u B)
    (hweak : ∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ x in Ω, fderiv ℝ χ x (WithLp.toLp 2 (A x (chartDifferential u x) + F x)) = 0)
    (U : W1p volume B 2)
    (hU : W1p.gradient U =ᵐ[volume.restrict B] fun q => rsVec (chartDifferential u q))
    (φ : 𝓓(B, ℝ)) :
    energyFormH1 (fun q => rsMat (A q)) 0 0 U (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ x in B, ⟪-rsVec (F x), ∇ (φ : ChartPlane → ℝ) x⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (B : Set ChartPlane)) := isFiniteMeasure_restrict.2 hB
  have hm := B.isOpen.measurableSet
  set χ : ChartPlane → ℝ := (φ : ChartPlane → ℝ)
  have hχs : tsupport χ ⊆ B := φ.tsupport_subset
  have hχc : HasCompactSupport χ := φ.hasCompactSupport
  have hχd : ContDiff ℝ ∞ χ := φ.contDiff
  have hdχ : Continuous (fderiv ℝ χ) := hχd.continuous_fderiv (by simp)
  obtain ⟨K₀, hK₀⟩ := hdχ.bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
  set Kχ := max K₀ 0
  have hKχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ Kχ := fun x => (hK₀ x).trans (le_max_left _ _)
  have hAB : AEStronglyMeasurable A (volume.restrict B) :=
    hA.mono_measure (Measure.restrict_mono hBΩ le_rfl)
  have hFB : AEStronglyMeasurable F (volume.restrict B) :=
    hF.mono_measure (Measure.restrict_mono hBΩ le_rfl)
  have hdu : AEStronglyMeasurable (chartDifferential u) (volume.restrict B) :=
    (rsh_chartDifferential_measurable u).aestronglyMeasurable
  have hAdu : AEStronglyMeasurable (fun x => A x (chartDifferential u x)) (volume.restrict B) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hAB.prodMk hdu)
  set I₁ : ChartPlane → ℝ := fun x => fderiv ℝ χ x (rsVec (A x (chartDifferential u x)))
  set I₂ : ChartPlane → ℝ := fun x => fderiv ℝ χ x (rsVec (F x))
  have hI₁m : AEStronglyMeasurable I₁ (volume.restrict B) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hdχ.aestronglyMeasurable.prodMk (rs_continuous_vec.comp_aestronglyMeasurable hAdu))
  have hI₂m : AEStronglyMeasurable I₂ (volume.restrict B) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hdχ.aestronglyMeasurable.prodMk (rs_continuous_vec.comp_aestronglyMeasurable hFB))
  have hI₁ : Integrable I₁ (volume.restrict B) := by
    refine Integrable.of_bound hI₁m (Kχ * (2 * (|Lam| * L))) ((ae_restrict_iff' hm).2
      (Eventually.of_forall fun x hx => ?_))
    have hdx : ‖chartDifferential u x‖ ≤ L := by
      refine (rs_norm_le_norm_vec _).trans ?_
      rw [rsh_norm_vec_chartDifferential]
      exact norm_fderiv_le_of_lipschitzOn ℝ (B.isOpen.mem_nhds hx) hL
    have hAx : ‖A x‖ ≤ |Lam| := (hAb x (hBΩ hx)).trans (le_abs_self _)
    calc ‖I₁ x‖ ≤ ‖fderiv ℝ χ x‖ * ‖rsVec (A x (chartDifferential u x))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Kχ * (2 * (|Lam| * L)) := by
          gcongr
          · exact hKχ x
          · refine (rs_norm_vec_le _).trans ?_
            gcongr
            exact ((A x).le_opNorm _).trans (mul_le_mul hAx hdx (norm_nonneg _) (abs_nonneg _))
  have hI₂ : Integrable I₂ (volume.restrict B) := by
    refine Integrable.of_bound hI₂m (Kχ * (2 * M)) ((ae_restrict_iff' hm).2
      (Eventually.of_forall fun x hx => ?_))
    calc ‖I₂ x‖ ≤ ‖fderiv ℝ χ x‖ * ‖rsVec (F x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Kχ * (2 * M) := by
          gcongr
          · exact hKχ x
          · exact (rs_norm_vec_le _).trans (by gcongr; exact hFb x (hBΩ hx))
  have hz : ∀ s : Set ChartPlane, tsupport χ ⊆ s → ∀ v : ChartPlane → ChartPlane,
      ∫ x in s, fderiv ℝ χ x (v x) = ∫ x, fderiv ℝ χ x (v x) := fun s hs v =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hs h)]
  have h0 := hweak χ hχd hχc (hχs.trans hBΩ)
  rw [hz _ (hχs.trans hBΩ), ← hz _ hχs] at h0
  have hsplit : ∀ x, fderiv ℝ χ x (WithLp.toLp 2 (A x (chartDifferential u x) + F x)) =
      I₁ x + I₂ x := fun x => by
    simp only [I₁, I₂, WithLp.toLp_add, map_add]
  simp_rw [hsplit] at h0
  rw [integral_add hI₁ hI₂] at h0
  have hR : ∫ x in B, ⟪-rsVec (F x), ∇ χ x⟫_ℝ = ∫ x in B, I₁ x := by
    rw [show ∫ x in B, I₁ x = -∫ x in B, I₂ x by linarith, ← integral_neg]
    congr 1
    funext x
    rw [inner_neg_left, real_inner_comm, inner_gradient_left]
  rw [hR, energyFormH1_def]
  have hφg : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict B] ∇ χ := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  refine integral_congr_ae ?_
  filter_upwards [hU, hφg] with x hx hφx
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply]
  rw [hx, hφx, rsVec, WithLp.ofLp_toLp, rsMat_mulVec, rs_dot_eq_inner, inner_gradient_left]

theorem rsMat_continuous : Continuous rsMat := by
  have h := LinearMap.continuous_of_finiteDimensional
    ((LinearMap.toMatrix' : (Covector →ₗ[ℝ] Covector) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ).toLinearMap
      ∘ₗ ContinuousLinearMap.coeLM ℝ)
  exact h

set_option maxHeartbeats 1000000 in
/-- **The interior De Giorgi–Nash premise holds**, from `rsh_div_osc`. -/
theorem reconstructionDeGiorgiDivergencePremise_holds :
    ReconstructionDeGiorgiDivergencePremise := by
  intro lam Lam R hlam hR
  set lam' : ℝ := lam / 4 with hlam'
  have hlam'0 : 0 < lam' := by positivity
  obtain ⟨α₀, C₀, hα₀, hα₀1, hC₀, hosc⟩ := rsh_div_osc (ι := Fin 2)
    (mu := (volume : Measure ChartPlane)) (lam := lam') (Lam := 2 * (Lam.toNNReal : ℝ) + lam)
  set vB : ℝ := volume.real (ball (0 : ChartPlane) 1) with hvol
  have hvol0 : 0 ≤ vB := measureReal_nonneg
  set N₀ : ℝ := √vB + 2 * R / lam' with hN₀
  have hN₀0 : 0 ≤ N₀ := by positivity
  set Rα : ℝ := R ^ (-α₀) with hRα
  have hRα0 : 0 < Rα := Real.rpow_pos_of_pos hR _
  set C : ℝ := max (2 * C₀ * Rα * N₀) (8 * Rα) with hC
  refine ⟨⟨α₀, hα₀.le⟩, by exact_mod_cast hα₀, C, ?_⟩
  intro Ω K A F u M hΩ hK hA hF hell hAb hFb ⟨L, hL⟩ huM hweak
  have hM0 : ∀ x ∈ Ω, (0 : ℝ) ≤ M := fun x hx => (abs_nonneg _).trans (huM x hx)
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hxΩ : x ∈ Ω := hK (self_subset_cthickening K hx)
  have hM := hM0 x hxΩ
  rw [Real.coe_toNNReal _ (mul_nonneg ((le_max_right _ _).trans' (by positivity)) hM)]
  show dist (u x) (u y) ≤ C * M * dist x y ^ (α₀ : ℝ)
  set d := dist x y with hd
  have hBΩ : ball x R ⊆ Ω :=
    ball_subset_closedBall.trans ((closedBall_subset_cthickening hx R).trans hK)
  have hyΩ : y ∈ Ω := hK (self_subset_cthickening K hy)
  rcases (dist_nonneg : 0 ≤ d).eq_or_lt with hd0 | hd0
  · have hxy : x = y := dist_eq_zero.1 hd0.symm
    rw [hxy, dist_self]
    have : 0 ≤ C := (le_max_right _ _).trans' (by positivity)
    positivity
  have hdα : (d / R) ^ α₀ = d ^ α₀ * Rα := by
    rw [Real.div_rpow hd0.le hR.le, hRα, Real.rpow_neg hR.le, div_eq_mul_inv]
  by_cases hdR : d < R / 4
  · -- The oscillation estimate on `B(x, 2d)`.
    set s := 2 * d
    have hs : 0 < s := by positivity
    have hsR : s ≤ R / 2 := by simp only [s]; linarith
    set B : Opens ChartPlane := ⟨ball x R, isOpen_ball⟩
    have hBfin : volume (B : Set ChartPlane) ≠ ⊤ := measure_ball_lt_top.ne
    obtain ⟨U, hUv, hUg⟩ := rsh_w1p_of_lipschitz hBfin (hL.mono hBΩ)
      (fun z hz => huM z (hBΩ hz))
    have hEll := rs_uniformlyEllipticOn (S := (B : Set ChartPlane)) hlam
      (fun q hq => hell q (hBΩ hq)) (fun q hq => hAb q (hBΩ hq))
    have hAm : AEStronglyMeasurable (fun q => rsMat (A q)) (volume.restrict B) :=
      rsMat_continuous.comp_aestronglyMeasurable
        (hA.mono_measure (Measure.restrict_mono hBΩ le_rfl))
    have hGm : AEStronglyMeasurable (fun q => -rsVec (F q)) (volume.restrict B) :=
      (rs_continuous_vec.comp_aestronglyMeasurable
        (hF.mono_measure (Measure.restrict_mono hBΩ le_rfl))).neg
    have hGb : ∀ q ∈ (B : Set ChartPlane), ‖-rsVec (F q)‖ ≤ 2 * M := fun q hq => by
      rw [norm_neg]
      exact (rs_norm_vec_le _).trans (by gcongr; exact hFb q (hBΩ hq))
    have hEq := rsh_energy_eq hBΩ hBfin hA hAb hF hFb (hL.mono hBΩ) hweak U hUg
    obtain ⟨m', hm'⟩ := hosc (Omega := B) (u := U) (x₀ := x) (R := R) (s := s) hEll hAm hGm hGb
      hEq hs hsR subset_rfl
    set Λ := C₀ * (s / R) ^ α₀ *
      (R ^ (-((Fintype.card (Fin 2) : ℕ) : ℝ) / 2) *
        √(∫ z in ball x R, W1p.value U z ^ 2) + R * (2 * M) / lam') with hΛ
    have hsB : ball x s ⊆ ball x R := ball_subset_ball (by linarith)
    have hae : ∀ᵐ z ∂volume.restrict (ball x s), u z ∈ Icc m' (m' + Λ) := by
      filter_upwards [hm', ae_restrict_of_ae_restrict_of_subset hsB hUv] with z hz hzu
      rwa [← hzu]
    have hev := rsh_mem_Icc_of_ae isOpen_ball ((hL.continuousOn).mono (hsB.trans hBΩ)) hae
    have hxs := hev x (mem_ball_self hs)
    have hys := hev y (by rw [mem_ball, dist_comm]; simp only [s]; linarith)
    have hdist : dist (u x) (u y) ≤ Λ := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hxs.1, hxs.2, hys.1, hys.2]
    -- Bound `Λ`.
    have hint : ∫ z in ball x R, W1p.value U z ^ 2 ≤ M ^ 2 * (R ^ 2 * vB) := by
      have hcg : ∫ z in ball x R, W1p.value U z ^ 2 = ∫ z in ball x R, u z ^ 2 :=
        integral_congr_ae (hUv.mono fun z hz => by simp only [hz])
      rw [hcg]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun z => u z ^ 2)
        (C := M ^ 2) measure_ball_lt_top (s := ball x R) fun z hz => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (huM z (hBΩ hz)) 2
      rw [Measure.addHaar_real_ball_of_pos _ _ hR, finrank_euclideanSpace, Fintype.card_fin]
        at h1
      exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact_mod_cast h1)
    have hsq : R ^ (-((Fintype.card (Fin 2) : ℕ) : ℝ) / 2) *
        √(∫ z in ball x R, W1p.value U z ^ 2) ≤ M * √vB := by
      have h2 : R ^ (-((Fintype.card (Fin 2) : ℕ) : ℝ) / 2) = R⁻¹ := by
        rw [Fintype.card_fin]; norm_num [Real.rpow_neg_one]
      rw [h2]
      have h3 : √(∫ z in ball x R, W1p.value U z ^ 2) ≤ M * R * √vB := by
        calc _ ≤ √(M ^ 2 * (R ^ 2 * vB)) := Real.sqrt_le_sqrt hint
          _ = M * R * √vB := by
              rw [← mul_assoc, ← mul_pow, Real.sqrt_mul (by positivity),
                Real.sqrt_sq (by positivity)]
      calc R⁻¹ * √(∫ z in ball x R, W1p.value U z ^ 2) ≤ R⁻¹ * (M * R * √vB) := by gcongr
        _ = M * √vB := by field_simp
    have h2α : (2 : ℝ) ^ α₀ ≤ 2 := by
      calc (2 : ℝ) ^ α₀ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₀1
        _ = 2 := Real.rpow_one 2
    have hsα : (s / R) ^ α₀ ≤ 2 * (d ^ α₀ * Rα) := by
      rw [show s / R = 2 * (d / R) by simp only [s]; ring,
        Real.mul_rpow (by norm_num) (by positivity), hdα]
      gcongr
    calc dist (u x) (u y) ≤ Λ := hdist
      _ ≤ C₀ * (2 * (d ^ α₀ * Rα)) * (M * √vB + R * (2 * M) / lam') := by
          simp only [hΛ]
          gcongr
      _ = 2 * C₀ * Rα * N₀ * M * d ^ α₀ := by simp only [hN₀]; ring
      _ ≤ C * M * d ^ α₀ := by
          gcongr
          exact le_max_left _ _
  · -- Large distances.
    have h14 : (1 / 4 : ℝ) ≤ (1 / 4) ^ α₀ := by
      calc (1 / 4 : ℝ) = (1 / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4) ^ α₀ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα₀1
    have hq : (1 / 4 : ℝ) ^ α₀ ≤ (d / R) ^ α₀ :=
      Real.rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ hR]; linarith) hα₀.le
    have hbig : 1 / 4 ≤ d ^ α₀ * Rα := hdα ▸ h14.trans hq
    calc dist (u x) (u y) ≤ |u x| + |u y| := by
          rw [Real.dist_eq]; exact abs_sub _ _
      _ ≤ M + M := add_le_add (huM x hxΩ) (huM y hyΩ)
      _ ≤ 8 * Rα * M * d ^ α₀ := by nlinarith
      _ ≤ C * M * d ^ α₀ := by
          gcongr
          exact le_max_right _ _

/-- **The stream-function `C^α` premise holds.** -/
theorem reconstructionFlatStreamHolderPremise_holds : ReconstructionFlatStreamHolderPremise :=
  reconstructionFlatStreamHolderPremise_of_deGiorgi reconstructionDeGiorgiDivergencePremise_holds

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionDeGiorgiDivergencePremise_holds
#print axioms PLaplaceGenus.reconstructionFlatStreamHolderPremise_holds
