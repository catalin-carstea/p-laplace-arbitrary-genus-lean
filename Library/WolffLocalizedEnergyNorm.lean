import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.Interior
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal

namespace PLaplaceGenus.Wolff

private theorem norm_of_ae_le_mul {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν : Measure X} {g : X → ℝ} (hg : MemLp g 2 ν) (v : Lp Y 2 ν) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂ν, ‖g x‖ ≤ C * ‖v x‖) : ‖hg.toLp g‖ ≤ C * ‖v‖ := by
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg.aestronglyMeasurable h 2
  rw [← eLpNorm_congr_ae hg.coeFn_toLp, ← Lp.eNorm_def, ← Lp.eNorm_def] at hE
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hE
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm] using hR

/-- The cutoff equation has forcing bounded by the L² datum and H¹
norm of the solution with constants from the coefficient and cutoff. -/
theorem eLpNorm_localizedForcing_le {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι → ℝ} {M N D : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hN0 : 0 ≤ N) (hD0 : 0 ≤ D)
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    (hψ : ContDiff ℝ ∞ ψ)
    (hψN : ∀ x, ‖ψ x‖ ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hdivD : ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D)
    (f : Lp ℝ 2 (μ.restrict Ω)) (u : W1p μ Ω 2)
    : (eLpNorm (localizedForcing a ψ f u) 2 (μ.restrict Ω)).toReal ≤
      N * ‖f‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖ := by
  let p (x : EuclideanSpace ℝ ι) := ψ x * f x
  let q (x : EuclideanSpace ℝ ι) := matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x)
  let r (x : EuclideanSpace ℝ ι) := matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)
  let s (x : EuclideanSpace ℝ ι) := W1p.value u x * divMatrixGradient a ψ x
  have hGrad := ContDiff.continuous_gradient hψ (by simp)
  have hPoint (x : EuclideanSpace ℝ ι) (η ξ : EuclideanSpace ℝ ι) : ‖matrixBilinearForm (a x) η ξ‖ ≤ M * ‖η‖ * ‖ξ‖ :=
    ((matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans (by gcongr; exact hM x)
  have hp : ∀ᵐ x ∂μ.restrict Ω, ‖p x‖ ≤ N * ‖f x‖ :=
    Filter.Eventually.of_forall fun x => by dsimp only [p]; rw [norm_mul]; gcongr; exact hψN x
  have hq : ∀ᵐ x ∂μ.restrict Ω, ‖q x‖ ≤ (M * N) * ‖W1p.gradient u x‖ :=
    Filter.Eventually.of_forall fun x => (hPoint _ _ _).trans <| by
      rw [mul_right_comm]
      gcongr
      exact hgradN x
  have hr : ∀ᵐ x ∂μ.restrict Ω, ‖r x‖ ≤ (M * N) * ‖W1p.gradient u x‖ :=
    Filter.Eventually.of_forall fun x => (hPoint _ _ _).trans <| by gcongr; exact hgradN x
  have hs : ∀ᵐ x ∂μ.restrict Ω, ‖s x‖ ≤ D * ‖W1p.value u x‖ :=
    Filter.Eventually.of_forall fun x => by dsimp only [s]; rw [norm_mul, mul_comm]; gcongr; exact hdivD x
  have hpM : MemLp p 2 (μ.restrict Ω) :=
    (Lp.memLp f).of_le_mul (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) hp
  have hqM : MemLp q 2 (μ.restrict Ω) := (Lp.memLp (W1p.gradient u)).of_le_mul
    (aestronglyMeasurable_matrixBilinearForm_apply hK.continuous.aestronglyMeasurable
      (Lp.aestronglyMeasurable _) hGrad.aestronglyMeasurable) hq
  have hrM : MemLp r 2 (μ.restrict Ω) := (Lp.memLp (W1p.gradient u)).of_le_mul
    (aestronglyMeasurable_matrixBilinearForm_apply hK.continuous.aestronglyMeasurable
      hGrad.aestronglyMeasurable (Lp.aestronglyMeasurable _)) hr
  have hsM : MemLp s 2 (μ.restrict Ω) := (Lp.memLp (W1p.value u)).of_le_mul
    ((Lp.aestronglyMeasurable _).mul (measurable_divMatrixGradient hK.continuous hψ).aestronglyMeasurable) hs
  have hForce : MemLp (localizedForcing a ψ f u) 2 (μ.restrict Ω) :=
    ((hpM.sub hqM).sub hrM).sub hsM
  rw [← eLpNorm_congr_ae hForce.coeFn_toLp, ← Lp.eNorm_def, toReal_eNorm]
  have hSum : hForce.toLp (localizedForcing a ψ f u) =
      hpM.toLp p - hqM.toLp q - hrM.toLp r - hsM.toLp s := by
    change (((hpM.sub hqM).sub hrM).sub hsM).toLp (p - q - r - s) = _
    rfl
  rw [hSum]
  have h1 := norm_of_ae_le_mul hpM f hN0 hp
  have h2 := norm_of_ae_le_mul hqM (W1p.gradient u) (mul_nonneg hM0 hN0) hq
  have h3 := norm_of_ae_le_mul hrM (W1p.gradient u) (mul_nonneg hM0 hN0) hr
  have h4 := norm_of_ae_le_mul hsM (W1p.value u) hD0 hs
  calc
    _ ≤ ‖hpM.toLp p - hqM.toLp q - hrM.toLp r‖ + ‖hsM.toLp s‖ := norm_sub_le _ _
    _ ≤ ‖hpM.toLp p - hqM.toLp q‖ + ‖hrM.toLp r‖ + ‖hsM.toLp s‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ (‖hpM.toLp p‖ + ‖hqM.toLp q‖) + ‖hrM.toLp r‖ + ‖hsM.toLp s‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ _ := by linarith

#print axioms eLpNorm_localizedForcing_le

end PLaplaceGenus.Wolff
