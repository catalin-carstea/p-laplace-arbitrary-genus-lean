import ReconstructionSchauderG1Sobolev
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Caccioppoli.Basic

/-!
# Reconstruction, G1: Caccioppoli's inequality for `-div(a ∇u) = -div G`

Tau Ceti proves Caccioppoli's inequality for a zeroth-order right-hand side. Here we derive the
divergence-form version (Gilbarg–Trudinger §8.2; Giaquinta–Martinazzi Theorem 4.4): for
`u ∈ H¹(Ω)` with `∫ ⟨a ∇u, ∇φ⟩ = ∫ ⟨G, ∇φ⟩` for all test functions, `G` bounded by `K` on `Ω`
and `a` uniformly elliptic,

`∫_{B_r} ‖∇u‖² ≤ A (C / (R - r))² ∫_{B_R} u² + c ∫_{B_R} ‖G‖²`

with `A`, `c` depending only on `λ, Λ` (`rs_caccioppoli_ball`). The weak equation is extended to
`H¹₀(Ω)` by `TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner`, tested against `ψ² u`, and the
`G`-terms are absorbed with Young's inequality.
-/

noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace Matrix
open scoped NNReal ContDiff Topology Distributions Gradient InnerProductSpace

namespace PLaplaceGenus

open TauCeti TauCeti.PDE

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The pointwise Young inequality of the Caccioppoli argument. -/
theorem rs_young {lam : ℝ} (hlam : 0 < lam) (p q : ℝ) (G gx d : E) :
    2 / lam * ⟪G, p • (p • gx + q • d) + (p * q) • d⟫_ℝ ≤
      1 / 2 * (p ^ 2 * ‖gx‖ ^ 2) + (2 / lam ^ 2 + 2 / lam) * (p ^ 2 * ‖G‖ ^ 2) +
        2 / lam * (‖d‖ ^ 2 * q ^ 2) := by
  have hexp : ⟪G, p • (p • gx + q • d) + (p * q) • d⟫_ℝ =
      p ^ 2 * ⟪G, gx⟫_ℝ + 2 * (p * q * ⟪G, d⟫_ℝ) := by
    simp only [inner_add_right, inner_smul_right]
    ring
  rw [hexp]
  have hs1 : ⟪G, gx⟫_ℝ ≤ ‖G‖ * ‖gx‖ := real_inner_le_norm _ _
  have hs2 : |⟪G, d⟫_ℝ| ≤ ‖G‖ * ‖d‖ := abs_real_inner_le_norm _ _
  obtain ⟨t, ht⟩ : ∃ t, t = ‖G‖ / lam := ⟨_, rfl⟩
  have hP1 : 2 / lam * ⟪G, gx⟫_ℝ ≤ 1 / 2 * ‖gx‖ ^ 2 + 2 * t ^ 2 := by
    have : 2 / lam * ⟪G, gx⟫_ℝ ≤ 2 * t * ‖gx‖ := by
      calc 2 / lam * ⟪G, gx⟫_ℝ ≤ 2 / lam * (‖G‖ * ‖gx‖) :=
            mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = 2 * t * ‖gx‖ := by rw [ht]; field_simp
    nlinarith [sq_nonneg (‖gx‖ - 2 * t)]
  have hP2 : p * q * ⟪G, d⟫_ℝ ≤ 1 / 2 * (p ^ 2 * ‖G‖ ^ 2) + 1 / 2 * (‖d‖ ^ 2 * q ^ 2) := by
    have h1 : p * q * ⟪G, d⟫_ℝ ≤ |p| * |q| * (‖G‖ * ‖d‖) := by
      calc p * q * ⟪G, d⟫_ℝ ≤ |p * q * ⟪G, d⟫_ℝ| := le_abs_self _
        _ = |p| * |q| * |⟪G, d⟫_ℝ| := by rw [abs_mul, abs_mul]
        _ ≤ |p| * |q| * (‖G‖ * ‖d‖) := mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hp2 : |p| ^ 2 = p ^ 2 := sq_abs p
    have hq2 : |q| ^ 2 = q ^ 2 := sq_abs q
    have e1 : (|p| * ‖G‖ - |q| * ‖d‖) ^ 2 =
        p ^ 2 * ‖G‖ ^ 2 + ‖d‖ ^ 2 * q ^ 2 - 2 * (|p| * |q| * (‖G‖ * ‖d‖)) := by
      rw [← hp2, ← hq2]; ring
    nlinarith [sq_nonneg (|p| * ‖G‖ - |q| * ‖d‖)]
  have hc3 : 2 * t ^ 2 = 2 / lam ^ 2 * ‖G‖ ^ 2 := by rw [ht]; field_simp
  have hp0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hA1 : 2 / lam * (p ^ 2 * ⟪G, gx⟫_ℝ) ≤
      p ^ 2 * (1 / 2 * ‖gx‖ ^ 2) + p ^ 2 * (2 / lam ^ 2 * ‖G‖ ^ 2) := by
    rw [← hc3, ← mul_add]
    calc 2 / lam * (p ^ 2 * ⟪G, gx⟫_ℝ) = p ^ 2 * (2 / lam * ⟪G, gx⟫_ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP1 hp0
  have hA2 : 2 / lam * (2 * (p * q * ⟪G, d⟫_ℝ)) ≤
      2 / lam * (p ^ 2 * ‖G‖ ^ 2) + 2 / lam * (‖d‖ ^ 2 * q ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ 4 / lam)
    have e2 : 2 / lam * (2 * (p * q * ⟪G, d⟫_ℝ)) = 4 / lam * (p * q * ⟪G, d⟫_ℝ) := by ring
    have e3 : 4 / lam * (1 / 2 * (p ^ 2 * ‖G‖ ^ 2) + 1 / 2 * (‖d‖ ^ 2 * q ^ 2)) =
        2 / lam * (p ^ 2 * ‖G‖ ^ 2) + 2 / lam * (‖d‖ ^ 2 * q ^ 2) := by ring
    linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- The cutoff form of Caccioppoli's inequality. -/
theorem rs_caccioppoli_cutoff {Ω : Opens E} {A : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam K : ℝ}
    (h : UniformlyEllipticOn (Ω : Set E) A lam Lam)
    (hA : AEStronglyMeasurable A (volume.restrict (Ω : Set E)))
    {G : E → E} (hG : AEStronglyMeasurable G (volume.restrict (Ω : Set E)))
    (hGK : ∀ x ∈ (Ω : Set E), ‖G x‖ ≤ K)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {u : W1p volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Ω : Set E)) :
    ∫ x in Ω, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ≤
      2 * ((2 * Lam / lam) ^ 2 + 2 / lam) * (∫ x in Ω, ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2)
        + ∫ x in Ω, ψ x ^ 2 * (2 * (2 / lam ^ 2 + 2 / lam) * ‖G x‖ ^ 2) := by
  have hlam := h.pos
  have hLam0 : 0 ≤ Lam := h.pos.le.trans h.le
  have hm := Ω.isOpen.measurableSet
  obtain ⟨v, -, hgrad, hstep⟩ :=
    h.exists_setIntegral_sq_mul_norm_gradient_sq_le_energyFormH1 hA u hψ hcpt hts
  have hcoeff : MemLp (fun x => energyIntegrand (A x) 0 0) ⊤ (volume.restrict (Ω : Set E)) :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0) hLam0 hA
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x hx η ξ => h.upper_bound hx η ξ) (fun _ _ => by simp) (fun _ _ => by simp)
  have hGc : MemLp (fun x => G x - 0) 2 (volume.restrict (Ω : Set E)) :=
    MemLp.of_bound (by simpa using hG) K
      ((ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => by simpa using hGK x hx))
  have hE := forall_energyFormH1_restrictL_eq_inner le_rfl hcoeff hu hGc v
  rw [W1p.restrictL_self, L2.inner_def] at hE
  obtain ⟨Mψ, hMψ, hψM, hgradM⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hψ2m : AEStronglyMeasurable (fun x => ψ x ^ 2) (volume.restrict (Ω : Set E)) :=
    (hψ.continuous.pow 2).aestronglyMeasurable
  have hψ2b : ∀ᵐ x ∂(volume.restrict (Ω : Set E)), ‖ψ x ^ 2‖ ≤ Mψ ^ 2 :=
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψM x) 2
  have hI1 : Integrable (fun x => ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.gradient u)).integrable_norm_pow two_ne_zero).bdd_mul hψ2m hψ2b
  have hgrad2 : AEStronglyMeasurable (fun x => ‖∇ ψ x‖ ^ 2) (volume.restrict (Ω : Set E)) :=
    ((ContDiff.continuous_gradient hψ (by simp)).norm.pow 2).aestronglyMeasurable
  have hI2 : Integrable (fun x => ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2)
      (volume.restrict (Ω : Set E)) :=
    (Lp.memLp (W1p.value u)).integrable_sq.bdd_mul hgrad2 (c := Mψ ^ 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow, abs_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgradM x) 2)
  have hI3 : Integrable (fun x => ψ x ^ 2 * ‖G x‖ ^ 2) (volume.restrict (Ω : Set E)) := by
    refine (integrable_const (Mψ ^ 2 * K ^ 2)).mono' (hψ2m.mul (hG.norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_norm]
    have h1 : |ψ x| ^ 2 ≤ Mψ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hψM x) 2
    have h2 : ‖G x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hGK x hx) 2
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hIe := L2.integrable_inner (𝕜 := ℝ) hGc.toLp (W1p.gradient (v : W1p volume Ω 2))
  -- The pointwise Young inequality.
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
      2 / lam * ⟪(hGc.toLp _ : E → E) x, (W1p.gradient (v : W1p volume Ω 2) : E → E) x⟫_ℝ ≤
        1 / 2 * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) + (2 / lam ^ 2 + 2 / lam) * (ψ x ^ 2 * ‖G x‖ ^ 2) +
          2 / lam * (‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2) := by
    filter_upwards [hGc.coeFn_toLp, hgrad] with x hx hgx
    rw [hx, hgx, sub_zero]
    exact rs_young hlam _ _ _ _ _
  have hint : 2 / lam * ∫ x in Ω, ⟪(hGc.toLp _ : E → E) x,
      (W1p.gradient (v : W1p volume Ω 2) : E → E) x⟫_ℝ ≤
        1 / 2 * (∫ x in Ω, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) +
        (2 / lam ^ 2 + 2 / lam) * (∫ x in Ω, ψ x ^ 2 * ‖G x‖ ^ 2) +
        2 / lam * ∫ x in Ω, ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2 := by
    rw [← integral_const_mul]
    refine (integral_mono_ae (hIe.const_mul _) ?_ hpt).trans_eq ?_
    · exact (((hI1.const_mul _).add (hI3.const_mul _)).add (hI2.const_mul _) :)
    · have h12 : Integrable (fun x => 1 / 2 * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) +
          (2 / lam ^ 2 + 2 / lam) * (ψ x ^ 2 * ‖G x‖ ^ 2)) (volume.restrict (Ω : Set E)) :=
        (hI1.const_mul _).add (hI3.const_mul _)
      rw [integral_add h12 (hI2.const_mul _),
        integral_add (hI1.const_mul _) (hI3.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul]
  have hfin : ∫ x in Ω, ψ x ^ 2 * (2 * (2 / lam ^ 2 + 2 / lam) * ‖G x‖ ^ 2) =
      2 * (2 / lam ^ 2 + 2 / lam) * ∫ x in Ω, ψ x ^ 2 * ‖G x‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [hfin]
  rw [← hE] at hint
  linarith

/-- **Caccioppoli's inequality on concentric balls** for `-div(a ∇u) = -div G`. -/
theorem rs_caccioppoli_ball :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens E} {A : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam K : ℝ},
      UniformlyEllipticOn (Ω : Set E) A lam Lam →
      AEStronglyMeasurable A (volume.restrict (Ω : Set E)) →
      ∀ {G : E → E}, AEStronglyMeasurable G (volume.restrict (Ω : Set E)) →
      (∀ x ∈ (Ω : Set E), ‖G x‖ ≤ K) → IsFiniteMeasure (volume.restrict (Ω : Set E)) →
      ∀ {u : W1p volume Ω 2},
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      ∀ (x₀ : E) {r R : ℝ}, r < R → ball x₀ R ⊆ (Ω : Set E) →
      ∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2 ≤
        2 * ((2 * Lam / lam) ^ 2 + 2 / lam) * (C / (R - r)) ^ 2 *
            (∫ x in ball x₀ R, W1p.value u x ^ 2)
          + ∫ x in ball x₀ R, 2 * (2 / lam ^ 2 + 2 / lam) * ‖G x‖ ^ 2 := by
  obtain ⟨C, hC, hloc⟩ :=
    exists_setIntegral_ball_norm_gradient_sq_le_add_setIntegral_of_cutoff (ι := Fin 2)
  refine ⟨C, hC, ?_⟩
  intro Ω A lam Lam K h hA G hG hGK hfin u hu x₀ r R hrR hball
  have hlam := h.pos
  have hm := Ω.isOpen.measurableSet
  have hgi : Integrable (fun x => 2 * (2 / lam ^ 2 + 2 / lam) * ‖G x‖ ^ 2)
      (volume.restrict (Ω : Set E)) := by
    refine (integrable_const (2 * (2 / lam ^ 2 + 2 / lam) * K ^ 2)).mono'
      ((hG.norm.pow 2).const_mul _) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact hGK x hx
  exact hloc u (by positivity) hgi (Eventually.of_forall fun x => by positivity) hrR hball
    fun ψ hψ hcpt hts => rs_caccioppoli_cutoff h hA hG hGK hu hψ hcpt hts

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_young
#print axioms PLaplaceGenus.rs_caccioppoli_cutoff
#print axioms PLaplaceGenus.rs_caccioppoli_ball
