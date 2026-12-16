import RegularizedDirichletAmbientLift
import BoundedRecoveryDirichletRemainders
import HalfSpaceRecoverySmoothLifts
import RegularizedDirichletRecoverySolutions
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal NNReal Topology Distributions InnerProductSpace Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The two ambient lifts have different roles. The approximate lift
specifies the Dirichlet minimization on the entire bounded patch. The
fixed smooth lift gives the uniform equation near the flat face. -/
structure AmbientRegularizedRecovery
    (D V H : Opens E) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p Vol D (ENNReal.ofReal p)) [IsFiniteMeasure ((Vol).restrict (D : Set E))]
    (hDH : D ≤ H) (hpq : ENNReal.ofReal p ≤ 2)
    (g₂ : W1p Vol H 2) (A : E → E →L[ℝ] E) where
  epsilon : ℕ → ℝ
  viscosity : ℕ → ℝ
  epsilon_pos : ∀ n, 0 < epsilon n
  viscosity_pos : ∀ n, 0 < viscosity n
  correction : ℕ → W1p0 Vol H 2
  liftTests : ℕ → 𝓓(V, ℝ)
  liftH : ℕ → W1p Vol H 2
  weak : ∀ n {W : Opens E}, W ≤ D → ∀ φ : 𝓓(W, ℝ),
    ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (regularizedFactoredFlux (p / 2 - 1) (epsilon n) (viscosity n)
        (A x) (W1p.gradient ((correction n : W1p Vol H 2) + g₂) x)) = 0
  approx_zeroTrace : ∀ n, ((correction n : W1p Vol H 2) + g₂) - liftH n ∈ w1p0Submodule Vol H 2
  approx_lift_value : ∀ n, (W1p.value (liftH n) : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)]
    fun x => W1p.value g₂ x + liftTests n x
  tendsto_actual : Tendsto (fun n => W1p.ofExponentLEL hpq
    (W1p.restrictL hDH ((correction n : W1p Vol H 2) + g₂))) atTop (𝓝 u)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  value_bound : ∀ n, ‖W1p.value (correction n : W1p Vol H 2)‖ ≤ bound

set_option maxHeartbeats 5600000 in
/-- Realize the regularized Dirichlet recovery on a neighborhood of the
flat face. The lower-exponent solutions converge to the given primal weak
solution and the ambient residuals have uniformly L² values. -/
theorem exists_ambient_regularized_recovery
    {D V H : Opens E} [IsFiniteMeasure ((Vol).restrict (D : Set E))]
    [IsFiniteMeasure ((Vol).restrict (V : Set E))]
    (hDV : D ≤ V) (hVH : V ≤ H) (hV : Bornology.IsBounded (V : Set E))
    {c : E} {R : ℝ≥0} (hD : (D : Set E) ⊆ Metric.ball c (R : ℝ))
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (hpq : ENNReal.ofReal p ≤ 2)
    (g₁ w₁ : W1p Vol V (ENNReal.ofReal p)) (hw : w₁ ∈ w1p0Submodule Vol V (ENNReal.ofReal p))
    (g₂ : W1p Vol H 2)
    (hg : W1p.ofExponentLEL hpq (W1p.restrictL (hDV.trans hVH) g₂) = W1p.restrictL hDV g₁)
    (A : E → E →L[ℝ] E) (M N : ℝ≥0)
    (hA : AEStronglyMeasurable A ((Vol).restrict (D : Set E)))
    (hM : ∀ x, ‖A x‖ ≤ M)
    (hN : ∀ᵐ x ∂(Vol).restrict (D : Set E), ∀ v : E, ‖v‖ ≤ (N : ℝ) * ‖A x v‖)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate (ENNReal.ofReal p)]
    (hJ : MemLp (fun x => factoredGradientFlux (p - 2) (A x)
      (W1p.gradient (W1p.restrictL hDV (g₁ + w₁)) x)) q ((Vol).restrict (D : Set E)))
    (hweak : ∀ φ : 𝓓(D, ℝ), ∫ x in (D : Set E),
      ⟪factoredGradientFlux (p - 2) (A x) (W1p.gradient (W1p.restrictL hDV (g₁ + w₁)) x),
        ∇ (φ : E → ℝ) x⟫_ℝ = 0) :
    Nonempty (AmbientRegularizedRecovery D V H p (W1p.restrictL hDV (g₁ + w₁))
      (hDV.trans hVH) hpq g₂ A) := by
  let hDH := hDV.trans hVH
  let u := W1p.restrictL hDV (g₁ + w₁)
  obtain ⟨φ, lift, hLiftForm, hPhi, hLift⟩ :=
    exists_recoveryLifts_of_ambient_zeroTrace hDV hpq w₁ hw g₁ (W1p.restrictL hDH g₂) hg
  obtain ⟨ε, δ, v, hParams, _, _, hv, hW, hvlim⟩ :=
    exists_regularizedFactored_recoverySolutions hD hp₁ hp₂.le hpq A M N hA hM hN u hJ hweak lift hLift
  let φ₂ (n : ℕ) : W1p0 Vol V 2 :=
    ⟨W1p.ofTestFunctionₗ Vol V 2 (φ n), W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
  let Φ (n : ℕ) : 𝓓(H, ℝ) := TestFunction.monoCLM ℝ (φ n)
  have hΦ (n : ℕ) : (Φ n : E → ℝ) = φ n := by
    simp [Φ, TestFunction.monoCLM_apply, hVH]
  let gH n := (W1p0.extendByZeroL hVH (φ₂ n) : W1p Vol H 2) + g₂
  have hgH (n : ℕ) : W1p.restrictL hDH (gH n) = lift n := by
    rw [show gH n = _ from rfl, map_add, hLiftForm]
    rw [← W1p.restrictL_restrictL hVH hDV, W1p0.restrictL_extendByZeroL, add_comm]
  let z (n : ℕ) : W1p0 Vol D 2 := ⟨v n - lift n, hv n⟩
  let f (n : ℕ) : W1p0 Vol H 2 :=
    W1p0.extendByZeroL hVH (φ₂ n + W1p0.extendByZeroL hDV (z n))
  have hZ (n : ℕ) : v n - W1p.restrictL hDH (gH n) ∈ w1p0Submodule Vol D 2 := by
    rw [hgH]; exact hv n
  have hReg (n : ℕ) := ambient_regularized_dirichlet_lift hDH (v n) (gH n) (hZ n) A (hW n)
  have hRegForm (n : ℕ) :
      ((W1p0.extendByZeroL hDH ⟨v n - W1p.restrictL hDH (gH n), hZ n⟩ : W1p0 Vol H 2) : W1p Vol H 2) +
        gH n = (f n : W1p Vol H 2) + g₂ := by
    have hzForm : (⟨v n - W1p.restrictL hDH (gH n), hZ n⟩ : W1p0 Vol D 2) = z n := by
      apply Subtype.ext
      change v n - W1p.restrictL hDH (gH n) = v n - lift n
      rw [hgH]
    rw [hzForm]
    change (W1p0.extendByZeroL hDH (z n) : W1p Vol H 2) +
      ((W1p0.extendByZeroL hVH (φ₂ n) : W1p Vol H 2) + g₂) = (f n : W1p Vol H 2) + g₂
    dsimp only [f]
    rw [map_add, Submodule.coe_add, W1p0.extendByZeroL_extendByZeroL, ← add_assoc, add_comm _ (W1p0.extendByZeroL hVH (φ₂ n) : W1p Vol H 2)]
  have hRead (n : ℕ) : W1p.restrictL hDH ((f n : W1p Vol H 2) + g₂) = v n := by
    have h := (hReg n).1
    rwa [hRegForm n] at h
  have hLower (n : ℕ) : W1p.ofExponentLEL hpq (φ₂ n : W1p Vol V 2) =
      W1p.ofTestFunctionₗ Vol V (ENNReal.ofReal p) (φ n) := by
    apply W1p.ext_value
    apply Lp.ext
    rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
    exact (W1p.value_ofTestFunctionₗ_ae (p := 2) (φ n)).trans
      (W1p.value_ofTestFunctionₗ_ae (p := ENNReal.ofReal p) (φ n)).symm
  have hPhi₂ : Tendsto (fun n => W1p.ofExponentLEL hpq (φ₂ n : W1p Vol V 2)) atTop (𝓝 w₁) := by
    simpa only [hLower] using hPhi
  have hzlim : Tendsto (fun n => W1p.ofExponentLEL hpq (z n : W1p Vol D 2)) atTop (𝓝 0) := by
    simpa only [u, z, map_sub, sub_self] using hvlim.sub hLift
  have hdim : Module.finrank ℝ E = 2 := by simp [E]
  obtain ⟨C, hC, hBound⟩ := exists_uniform_recovery_residual_L2_bound hdim hDV hVH hV hp₁ hp₂ hpq
    φ₂ z w₁ hPhi₂ hzlim
  refine ⟨⟨ε, δ, (fun n => (hParams n).1), (fun n => (hParams n).2), f, φ, gH,
    ?_, ?_, ?_, ?_, C, hC, hBound⟩⟩
  · intro n W hW φ
    have h := (hReg n).2.2 hW φ
    rwa [hRegForm n] at h
  · intro n
    have h := (hReg n).2.1
    rwa [hRegForm n] at h
  · intro n
    have h : (W1p0.extendByZeroL hVH (φ₂ n) : W1p Vol H 2) = W1p.ofTestFunctionₗ Vol H 2 (Φ n) := by
      apply Subtype.ext
      exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hVH (φ n)
    change (W1p.value ((W1p0.extendByZeroL hVH (φ₂ n) : W1p Vol H 2) + g₂) : E → ℝ) =ᵐ[_] _
    rw [h, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_add (W1p.value (W1p.ofTestFunctionₗ Vol H 2 (Φ n))) (W1p.value g₂),
      W1p.value_ofTestFunctionₗ_ae (p := 2) (Φ n)] with x ha hv
    rw [ha]
    change W1p.value (W1p.ofTestFunctionₗ Vol H 2 (Φ n)) x + W1p.value g₂ x = _
    rw [hv, show Φ n x = φ n x from congrFun (hΦ n) x, add_comm]
  · simpa only [hRead] using hvlim

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_ambient_regularized_recovery
