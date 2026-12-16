import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

/-!
# De Giorgi's oscillation estimate with a bounded divergence right-hand side

Tau Ceti proves De Giorgi's theorem for `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with `f ∈ Lʳ`
(`TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp`). This file proves the
oscillation estimate for a bounded right-hand side in divergence form, `-∂ᵢ(aⁱʲ ∂ⱼu) = -∂ᵢGⁱ`
with `‖G‖ ≤ M_G`, tested against test functions (Gilbarg–Trudinger, Theorem 8.24), by the same
argument: on a ball `B(x₀, ρ) ⊆ Ω` the Dirichlet problem with datum `G` has a solution
`w ∈ H¹₀(B)` (Lax–Milgram), Stampacchia's divergence-form bound
(`TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow_divergence` with `q = n + 2`) gives
`|w| ≤ K ρ M_G / λ`, and `u - w` solves the homogeneous equation on `B`. The rest is the proof of
`TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp`, with the error term
`ρ^(2 - n/r) ‖f‖_{Lʳ} / λ` replaced by `ρ M_G / λ`.
-/

noncomputable section

open Filter MeasureTheory Matrix Metric Module Set TopologicalSpace TauCeti TauCeti.PDE
  TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology Distributions InnerProductSpace Gradient

namespace PLaplaceGenus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]


set_option maxHeartbeats 400000 in
/-- **Splitting off a bounded divergence right-hand side on a ball.** -/
theorem rsh_div_split [Nonempty ι] :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam Mg : ℝ}
      {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable G (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖G x‖ ≤ Mg) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      0 < ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a 0 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤ K * ρ * Mg / lam := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  set q : ℝ≥0 := ⟨n + 2, by positivity⟩ with hqdef
  have hqr : (q : ℝ) = n + 2 := rfl
  obtain ⟨C, hC, hstamp⟩ := exists_ae_abs_value_le_mul_div_mul_rpow_divergence (mu := mu) (q := q)
    (by rw [hqr]; linarith) (by rw [hqr]; linarith)
  set ω := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hω : 0 < ω := measureReal_ball_pos _ _ one_pos
  refine ⟨C * ω ^ n⁻¹, by positivity, ?_⟩
  intro Omega a lam Lam Mg G u x₀ ρ h ha hG hGb hu hρ hball
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hBfin : mu B ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hBfin
  have hBell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam := h.mono_set hball
  have hBmeas : AEStronglyMeasurable a (mu.restrict B) :=
    ha.mono_measure (Measure.restrict_mono hball le_rfl)
  have hlam := h.pos
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hGb x₀ (hball (mem_ball_self hρ)))
  have hGBm : AEStronglyMeasurable G (mu.restrict B) :=
    hG.mono_measure (Measure.restrict_mono hball le_rfl)
  have hGbB : ∀ᵐ x ∂mu.restrict B, ‖G x‖ ≤ Mg :=
    (ae_restrict_iff' isOpen_ball.measurableSet).2
      (Eventually.of_forall fun x hx => hGb x (hball hx))
  have hG2 : MemLp (fun x => G x - (0 : EuclideanSpace ℝ ι)) 2 (mu.restrict B) := by
    simp only [sub_zero]; exact MemLp.of_bound hGBm Mg hGbB
  have hcoeffB := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hBell.upper_nonneg hBmeas aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => hBell.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)
  have hcoeffΩ := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => h.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)
  -- The equation of `u` on `B`, against `H¹₀(B)`.
  have huB := forall_energyFormH1_restrictL_eq_inner hB
    (hcoeffΩ.mono_measure (Measure.restrict_mono hball le_rfl)) hu hG2
  -- Coercivity on `B` (Poincaré).
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu B 2,
      eLpNorm (W1p.value (v : W1p mu B 2)) 2 (mu.restrict B) ≤
        P * ‖W1p.gradient (v : W1p mu B 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hBfin), fun v =>
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := mu) (p := 2) (q := 2)
        hBfin le_rfl (δ := 0) (by simp) (by rw [hfin]; positivity) v.2⟩
  have hPR : ∀ v : W1p0 mu B 2,
      ‖W1p.value (v : W1p mu B 2)‖ ≤ P.toReal * ‖W1p.gradient (v : W1p mu B 2)‖ :=
    fun v => by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
      rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at this
  have hlower : ∀ w : W1p0 mu B 2, lam / (P.toReal ^ 2 + 1) * ‖w‖ ^ 2 ≤
      energyFormH1 a 0 0 (w : W1p mu B 2) (w : W1p mu B 2) := fun w =>
    hBell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (gamma := 0) hBmeas
      aestronglyMeasurable_const (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => le_rfl) (hPR w)
  have hcoer : IsCoercive (energyFormH1L0 hcoeffB) :=
    isCoercive_energyFormH1L0 hcoeffB (by positivity) hlower
  -- The Dirichlet problem with datum `G` on `B`.
  set ℓ : StrongDual ℝ (W1p0 mu B 2) :=
    ((innerSL ℝ hG2.toLp).comp W1p.gradientL).comp (w1p0Submodule mu B 2).toSubmodule.subtypeL
  obtain ⟨w, hw, -⟩ := IsCoercive.existsUnique_forall_eq (V := ↥(W1p0 mu B 2)) hcoer ℓ
  have hw' : ∀ v : W1p0 mu B 2, energyFormH1 a 0 0 (w : W1p mu B 2) (v : W1p mu B 2) =
      -∫ x in (B : Set (EuclideanSpace ℝ ι)), ⟪-G x, W1p.gradient (v : W1p mu B 2) x⟫_ℝ ∂mu := by
    intro v
    rw [← energyFormH1L0_apply hcoeffB, hw v]
    simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.gradientL_apply,
      Submodule.subtypeL_apply, inner_neg_left, integral_neg, neg_neg]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG2.coeFn_toLp] with x hx
    rw [hx, sub_zero]
  have hGq : MemLp (fun x => -G x) q (mu.restrict B) :=
    (MemLp.of_bound hGBm Mg hGbB).neg
  have hwbound := hstamp (Omega := B) (c := 0) (gamma := 0) hBfin hBell hBmeas
    aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hGq hw'
  -- `‖-G‖_{L^q(B)} ≤ M_G |B|^(1/q)` and `|B| = ω ρⁿ`.
  have hBpos : 0 < mu.real (ball x₀ ρ) := measureReal_ball_pos _ _ hρ
  have hLq : (eLpNorm (fun x => -G x) q (mu.restrict B)).toReal ≤
      Mg * mu.real (ball x₀ ρ) ^ (q : ℝ)⁻¹ := by
    have h1 := eLpNorm_le_of_ae_bound (p := (q : ℝ≥0∞)) (f := fun x => -G x) hGBm.neg
      (hGbB.mono fun x hx => by rwa [norm_neg])
    have hq0 : ((q : ℝ≥0∞)).toReal = (q : ℝ) := rfl
    rw [hq0, Measure.restrict_apply_univ] at h1
    have h2 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin)
        ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMg, ← ENNReal.toReal_rpow] at h2
    calc _ ≤ _ := h2
      _ = Mg * mu.real (ball x₀ ρ) ^ (q : ℝ)⁻¹ := by rw [mul_comm]; rfl
  have hmeas : mu.real (ball x₀ ρ) ^ n⁻¹ = ρ * ω ^ n⁻¹ := by
    rw [Measure.addHaar_real_ball_of_pos _ _ hρ, finrank_euclideanSpace,
      Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    rw [show ((Fintype.card ι : ℕ) : ℝ) * n⁻¹ = 1 by simp only [n]; field_simp, Real.rpow_one]
  refine ⟨W1p.restrictL hB u - (w : W1p mu B 2), fun v => ?_, ?_⟩
  · rw [energyFormH1_sub_left hcoeffB, huB v, ← energyFormH1L0_apply hcoeffB, hw v]
    simp [ℓ]
  filter_upwards [hwbound, W1p.value_sub_ae (W1p.restrictL hB u) (w : W1p mu B 2),
    W1p.value_restrictL_ae hB u] with x hx hxs hxr
  rw [hxs, Pi.sub_apply, hxr, sub_sub_cancel]
  refine hx.trans ?_
  have hBq : mu.real (B : Set (EuclideanSpace ℝ ι)) = mu.real (ball x₀ ρ) := rfl
  rw [hBq]
  calc C * (eLpNorm (fun x => -G x) q (mu.restrict B)).toReal / lam *
        mu.real (ball x₀ ρ) ^ (n⁻¹ - (q : ℝ)⁻¹)
      ≤ C * (Mg * mu.real (ball x₀ ρ) ^ (q : ℝ)⁻¹) / lam *
        mu.real (ball x₀ ρ) ^ (n⁻¹ - (q : ℝ)⁻¹) := by gcongr
    _ = C * Mg / lam * (mu.real (ball x₀ ρ) ^ (q : ℝ)⁻¹ *
          mu.real (ball x₀ ρ) ^ (n⁻¹ - (q : ℝ)⁻¹)) := by ring
    _ = C * Mg / lam * mu.real (ball x₀ ρ) ^ n⁻¹ := by
        rw [← Real.rpow_add hBpos]; congr 2; ring
    _ = C * ω ^ n⁻¹ * ρ * Mg / lam := by rw [hmeas]; ring

set_option maxHeartbeats 1000000 in
/-- **Local boundedness** with a bounded divergence right-hand side. -/
theorem rsh_div_local_bound [Nonempty ι] {lam Lam : ℝ} :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Mg : ℝ}
      {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable G (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖G x‖ ≤ Mg) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          R * Mg / lam) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨K, hK, hsplit⟩ := rsh_div_split (mu := mu)
  obtain ⟨D₀, hD₀, hbound⟩ :=
    exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral (mu := mu) (lam := lam) (Lam := Lam)
  set ω := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  refine ⟨max (√2 * D₀) ((√2 * D₀ * √ω + 1) * K), lt_max_of_lt_left (by positivity), ?_⟩
  intro Omega a Mg G u x₀ R h ha hG hGb hu hR hball
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  obtain ⟨g, hg, hug⟩ := hsplit h ha hG hGb hu hR hball
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hGb x₀ (hball (mem_ball_self hR)))
  set W := K * R * Mg / lam
  have hW : 0 ≤ W := by have := h.pos; positivity
  have hgbound := hbound (Omega := B) (h.mono_set hball)
    (ha.mono_measure (Measure.restrict_mono hball le_rfl)) hg hR (subset_refl _)
  have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hsqrt := TauCeti.MeasureTheory.sqrt_integral_sq_le_of_ae_abs_sub_le
    (((Lp.memLp (W1p.value u)).integrable_sq).mono_measure (Measure.restrict_mono hball le_rfl))
    (hug.mono fun x hx => hx)
  rw [measureReal_restrict_apply_univ, Measure.sqrt_addHaar_real_ball mu x₀ hR] at hsqrt
  rw [finrank_euclideanSpace] at hsqrt
  have hR' : R ^ (-n / 2) * R ^ (n / 2) = 1 := by
    rw [← Real.rpow_add hR, neg_div, neg_add_cancel, Real.rpow_zero]
  filter_upwards [hgbound, ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (half_le_self hR.le)) hug] with x hx hxu
  set Q := R ^ (-n / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu)
  set P := R * Mg / lam
  have hP : 0 ≤ P := by have := h.pos; positivity
  have hWP : W = K * P := by simp only [W, P]; ring
  calc |W1p.value u x| ≤ |W1p.value g x| + |W1p.value u x - W1p.value g x| := by
        simpa using abs_add_le (W1p.value g x) (W1p.value u x - W1p.value g x)
    _ ≤ D₀ * R ^ (-n / 2) * √(∫ x in ball x₀ R, W1p.value g x ^ 2 ∂mu) + W := add_le_add hx hxu
    _ ≤ D₀ * R ^ (-n / 2) * (√2 * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          √2 * W * (R ^ (n / 2) * √ω)) + W := by gcongr
    _ = √2 * D₀ * Q + (√2 * D₀ * √ω + 1) * K * P := by
        rw [hWP]
        linear_combination (√2 * D₀ * K * P * √ω) * hR'
    _ ≤ max (√2 * D₀) ((√2 * D₀ * √ω + 1) * K) * Q +
          max (√2 * D₀) ((√2 * D₀ * √ω + 1) * K) * P := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

/-- **One step of oscillation decay** with a bounded divergence right-hand side. -/
theorem rsh_div_osc_step [Nonempty ι] {lam Lam : ℝ} :
    ∃ α C K : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Mg : ℝ}
      {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ s M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable G (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖G x‖ ≤ Mg) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      0 < s → s ≤ ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x| ≤ M) →
      essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ s)) -
          essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ s)) ≤
        C * (s / ρ) ^ α *
            (essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ)) -
              essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ))) +
          K * ρ * Mg / lam := by
  obtain ⟨α₀, C₀, hα₀, hα₀1, hC₀, hpow⟩ :=
    exists_ae_value_mem_Icc_add_mul_rpow_mul_sub (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨K, hK, hsplit⟩ := rsh_div_split (mu := mu)
  refine ⟨α₀, C₀, (2 * C₀ + 2) * K, hα₀, hα₀1, hC₀, by positivity, ?_⟩
  intro Omega a Mg G u x₀ ρ s M h ha hG hGb hu hs hsρ hball hM
  have hρ : 0 < ρ := hs.trans_le hsρ
  have : (ae (mu.restrict (ball x₀ s))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos mu x₀ hs).ne'
  obtain ⟨g, hg, hug⟩ := hsplit h ha hG hGb hu hρ hball
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hGb x₀ (hball (mem_ball_self hρ)))
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = K * ρ * Mg / lam := ⟨_, rfl⟩
  rw [← hWdef] at hug
  have hW0 : 0 ≤ W := by rw [hWdef]; have := h.pos; positivity
  set m := essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ))
  set m₁ := essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ))
  have hgI : ∀ᵐ x ∂mu.restrict (ball x₀ ρ), W1p.value g x ∈ Icc (m - W) (m₁ + W) := by
    filter_upwards [ae_le_essSup (isBoundedUnder_of_eventually_le (a := M)
        (hM.mono fun _ hx => (abs_le.1 hx).2)),
      ae_essInf_le (isBoundedUnder_of_eventually_ge (a := -M)
        (hM.mono fun _ hx => (abs_le.1 hx).1)), hug] with x hx₁ hx₂ hxg
    rw [abs_le] at hxg
    exact ⟨by linarith only [hx₂, hxg.2], by linarith only [hx₁, hxg.1]⟩
  obtain ⟨m', hm'⟩ := hpow (Omega := ⟨ball x₀ ρ, isOpen_ball⟩) (h.mono_set hball)
    (ha.mono_measure (Measure.restrict_mono hball le_rfl)) hg hs hsρ (subset_refl _) hgI
  have hosc := essSup_sub_essInf_le (f := (W1p.value u : EuclideanSpace ℝ ι → ℝ))
    (ν := mu.restrict (ball x₀ s)) (m := m' - W)
    (L := C₀ * (s / ρ) ^ α₀ * (m₁ + W - (m - W)) + 2 * W) <| by
    filter_upwards [hm', ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hsρ) hug]
      with x hx hxg
    rw [abs_le] at hxg
    exact ⟨by linarith only [hx.1, hxg.1], by linarith only [hx.2, hxg.2]⟩
  have hsρ1 : C₀ * (s / ρ) ^ α₀ ≤ C₀ :=
    mul_le_of_le_one_right hC₀.le
      (Real.rpow_le_one (by positivity) ((div_le_one hρ).2 hsρ) hα₀.le)
  calc _ ≤ C₀ * (s / ρ) ^ α₀ * (m₁ + W - (m - W)) + 2 * W := hosc
    _ = C₀ * (s / ρ) ^ α₀ * (m₁ - m) + (2 * (C₀ * (s / ρ) ^ α₀) + 2) * W := by ring
    _ ≤ C₀ * (s / ρ) ^ α₀ * (m₁ - m) + (2 * C₀ + 2) * W := by gcongr
    _ = _ := by rw [hWdef]; ring

/-- **De Giorgi's interior oscillation estimate with a bounded divergence right-hand side.**
Almost everywhere on `B(x₀, s)`, `0 < s ≤ R/2`, the function `u` takes values in an interval of
length `C (s / R)^α (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + R M_G / λ)`. -/
theorem rsh_div_osc [Nonempty ι] {lam Lam : ℝ} :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Mg : ℝ}
      {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R s : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable G (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖G x‖ ≤ Mg) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      0 < s → s ≤ R / 2 → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ s), W1p.value u x ∈ Icc m' (m' + C * (s / R) ^ α *
        (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          R * Mg / lam)) := by
  obtain ⟨α₀, C₀, K, hα₀, hα₀1, hC₀, hK, hosc⟩ :=
    rsh_div_osc_step (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨D, hD, hloc⟩ := rsh_div_local_bound (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨β, C, hβ, hβα, hC, hiter⟩ :=
    exists_le_mul_rpow_of_essOsc_step hα₀ hC₀.le hK.le hD.le (γ := 1) one_pos
  refine ⟨β, C, hβ, hβα.le.trans hα₀1, hC, ?_⟩
  intro Omega a Mg G u x₀ R s h ha hG hGb hu hs hsR hball
  have hR : 0 < R := by linarith only [hs, hsR]
  have hlam := h.pos
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hGb x₀ (hball (mem_ball_self hR)))
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = Mg / lam := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ,
      Q = R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) :=
    ⟨_, rfl⟩
  obtain ⟨M₀, hM₀def⟩ : ∃ M₀ : ℝ, M₀ = D * (Q + R ^ (1 : ℝ) * F) := ⟨_, rfl⟩
  have hM : ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤ M₀ := by
    filter_upwards [hloc h ha hG hGb hu hR hball] with x hx
    exact hx.trans_eq (by rw [hM₀def, hQdef, hFdef, Real.rpow_one]; ring)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun ρ => essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ)
      (mu.restrict (ball x₀ ρ)) - essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ)
        (mu.restrict (ball x₀ ρ)) := ⟨_, rfl⟩
  have hMρ : ∀ ρ, ρ ≤ R / 2 → ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x| ≤ M₀ :=
    fun ρ hρ => ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρ) hM
  obtain ⟨hφ0, hmono, hφR₁⟩ := essSup_sub_essInf_nonneg_monotoneOn_ball (mu := mu) x₀
    (φ := φ)
    (fun ρ => by rw [hφdef]) (half_pos hR) hM
  have hstep : ∀ s ρ, 0 < s → s ≤ ρ → ρ ≤ R / 2 →
      φ s ≤ C₀ * (s / ρ) ^ α₀ * φ ρ + K * ρ ^ (1 : ℝ) * F := by
    intro s ρ hs hsρ hρR₁
    have hρ : 0 < ρ := hs.trans_le hsρ
    have hρR : ball x₀ ρ ⊆ ball x₀ R := ball_subset_ball (hρR₁.trans (half_le_self hR.le))
    have := hosc h ha hG hGb hu hs hsρ (hρR.trans hball) (hMρ ρ hρR₁)
    simp only [hφdef, Real.rpow_one, hFdef]
    calc _ ≤ _ := this
      _ = _ := by ring
  have hφs := hiter hs hsR (by rw [hQdef]; positivity) (by rw [hFdef]; positivity) hmono hφ0
    (hM₀def ▸ hφR₁) hstep
  obtain ⟨hb₁, hb₂⟩ :=
    isBoundedUnder_le_abs.mp (isBoundedUnder_of_eventually_le (hMρ s hsR))
  rw [hφdef] at hφs
  refine ⟨essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ s)), ?_⟩
  filter_upwards [ae_le_essSup hb₁, ae_essInf_le hb₂] with x hx₁ hx₂
  refine ⟨hx₂, ?_⟩
  have hRF : R ^ (1 : ℝ) * F = R * Mg / lam := by rw [Real.rpow_one, hFdef]; ring
  rw [← hQdef, ← hRF]
  linarith only [hφs, hx₁]

end PLaplaceGenus

#print axioms PLaplaceGenus.rsh_div_split
#print axioms PLaplaceGenus.rsh_div_osc
