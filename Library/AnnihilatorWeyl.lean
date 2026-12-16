import AnnihilatorWeylKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Annihilators of `∂̄` are holomorphic densities (local, smooth tests)

Let `ℓ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ` annihilate `∂̄ v` for every smooth `v` with compact support in `U`.
For a bump `χ` centred at `c` with `closedBall c χ.rOut ⊆ U`, put `ψ = ∂̄χ` and
`a w = -π⁻¹ ℓ(z ↦ ψ z (z - w)⁻¹)`. Then `a` is holomorphic on `ball c χ.rIn`, and
`ℓ f = ∫ a f` for every smooth `f` with `tsupport f ⊆ ball c χ.rIn`.

The proof applies the hypothesis to `v = χ · Lf` (`L` the Cauchy transform), for which
`∂̄ v = f + ψ · Lf`, and writes `ψ · Lf` as a Bochner integral in `ℂ →ᵇ ℂ`.
-/

open MeasureTheory Set Metric Function Filter Topology Complex TauCeti
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace PLaplaceGenus

variable {c : ℂ}

/-- The complexified bump function. -/
def annCutC (χ : ContDiffBump c) : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ)

/-- The conjugate Wirtinger derivative `∂̄χ` of the bump. -/
def annPsi (χ : ContDiffBump c) : ℂ → ℂ := fun z => conjWirtingerDeriv (annCutC χ) z 1

/-- The density representing an annihilator of `∂̄` near `c`. -/
def annDensity (ℓ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ) (χ : ContDiffBump c) : ℂ → ℂ :=
  fun w => -((Real.pi : ℂ)⁻¹) * ℓ (annKer (annPsi χ) 1 w)

theorem contDiff_annCutC (χ : ContDiffBump c) : ContDiff ℝ ∞ (annCutC χ) :=
  ofRealCLM.contDiff.comp χ.contDiff

theorem support_annCutC_subset (χ : ContDiffBump c) :
    support (annCutC χ) ⊆ closedBall c χ.rOut := by
  intro z hz
  rw [← χ.tsupport_eq]
  apply subset_tsupport
  intro h
  apply hz
  simp [annCutC, h]

theorem tsupport_annCutC_subset (χ : ContDiffBump c) :
    tsupport (annCutC χ) ⊆ closedBall c χ.rOut :=
  closure_minimal (support_annCutC_subset χ) isClosed_closedBall

theorem hasCompactSupport_annCutC (χ : ContDiffBump c) : HasCompactSupport (annCutC χ) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall c χ.rOut) (isClosed_tsupport _)
    (tsupport_annCutC_subset χ)

theorem continuous_annPsi (χ : ContDiffBump c) : Continuous (annPsi χ) := by
  have hd : Continuous (fderiv ℝ (annCutC χ)) :=
    (contDiff_annCutC χ).continuous_fderiv (by simp)
  show Continuous fun z => conjWirtingerDeriv (annCutC χ) z 1
  simp only [conjWirtingerDeriv_apply]
  fun_prop

theorem hasCompactSupport_annPsi (χ : ContDiffBump c) : HasCompactSupport (annPsi χ) := by
  apply ((hasCompactSupport_annCutC χ).fderiv ℝ).mono
  intro z hz h
  apply hz
  simp [annPsi, conjWirtingerDeriv_apply, h]

theorem annPsi_eq_zero (χ : ContDiffBump c) : ∀ z ∈ ball c χ.rIn, annPsi χ z = 0 := by
  intro z hz
  have hev : annCutC χ =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    simp [annCutC, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  simp only [annPsi, hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
  simp

/-- **(ii) Holomorphy of the density.** -/
theorem differentiableOn_annDensity (ℓ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ) (χ : ContDiffBump c) :
    DifferentiableOn ℂ (annDensity ℓ χ) (ball c χ.rIn) := fun w hw =>
  ((ℓ.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_annKer (continuous_annPsi χ)
    (hasCompactSupport_annPsi χ) (annPsi_eq_zero χ) hw)).const_mul
      (-((Real.pi : ℂ)⁻¹))).differentiableAt.differentiableWithinAt

/-- **(i) Representation for smooth tests on a disk.** -/
theorem annihilator_eq_integral_of_contDiff (ℓ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ) {U : Set ℂ}
    (hℓ : ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      ∀ g : ℂ →ᵇ ℂ, (∀ z, g z = conjWirtingerDeriv v z 1) → ℓ g = 0)
    (χ : ContDiffBump c) (hχU : closedBall c χ.rOut ⊆ U)
    (f : ℂ →ᵇ ℂ) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ ball c χ.rIn) :
    ℓ f = ∫ z, annDensity ℓ χ z * f z := by
  have hψ := continuous_annPsi χ
  have hψs := hasCompactSupport_annPsi χ
  have hψ0 := annPsi_eq_zero χ
  have hfc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset (isCompact_closedBall c χ.rIn) (isClosed_tsupport _)
      (hfs.trans ball_subset_closedBall)
  set K := annKer (annPsi χ) 1 with hKdef
  have hKc : ContinuousOn K (ball c χ.rIn) := continuousOn_annKer hψ hψs hψ0
  have hf0 : ∀ w, w ∉ ball c χ.rIn → f w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun h => hw (hfs h))
  have hFcont : Continuous (fun w => f w • K w) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ ball c χ.rIn
    · exact f.continuous.continuousAt.smul ((hKc w hw).continuousAt (isOpen_ball.mem_nhds hw))
    · have h1 : w ∉ tsupport f := fun h => hw (hfs h)
      rw [notMem_tsupport_iff_eventuallyEq] at h1
      have hev : (fun _ => (0 : ℂ →ᵇ ℂ)) =ᶠ[𝓝 w] fun w => f w • K w := by
        filter_upwards [h1] with y hy
        simp only [Pi.zero_apply] at hy
        simp [hy]
      exact continuousAt_const.congr hev
  have hFs : HasCompactSupport (fun w => f w • K w) := hfc.smul_right
  have hFint : Integrable (fun w => f w • K w) := hFcont.integrable_of_hasCompactSupport hFs
  set G := ∫ w, f w • K w with hGdef
  have hGz : ∀ z, G z = annPsi χ z * ∫ w, (z - w)⁻¹ * f w := by
    intro z
    have h1 := (BoundedContinuousFunction.evalCLM ℂ z).integral_comp_comm hFint
    simp only [BoundedContinuousFunction.evalCLM_apply] at h1
    rw [← h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ ball c χ.rIn
    · show (f w • K w) z = annPsi χ z * ((z - w)⁻¹ * f w)
      rw [smul_apply, hKdef, annKer_apply hψ hψs hψ0 hw, pow_one, smul_eq_mul]
      ring
    · simp [hf0 w hw]
  have hℓG : ℓ G = ∫ w, f w * ℓ (K w) := by
    rw [← ℓ.integral_comp_comm hFint]
    simp
  -- the test function `v = χ · Lf`
  have hL : ContDiff ℝ ∞ (cauchyTransform (f : ℂ → ℂ)) :=
    hfc.contDiff_cauchyTransform (n := ⊤) hf
  set v : ℂ → ℂ := fun z => annCutC χ z • cauchyTransform (f : ℂ → ℂ) z with hvdef
  have hv : ContDiff ℝ ∞ v := (contDiff_annCutC χ).smul hL
  have hvs : HasCompactSupport v := (hasCompactSupport_annCutC χ).smul_right
  have hvU : tsupport v ⊆ U :=
    (tsupport_smul_subset_left _ _).trans ((tsupport_annCutC_subset χ).trans hχU)
  have hdv : ∀ z, conjWirtingerDeriv v z 1 = f z + annPsi χ z * cauchyTransform (f : ℂ → ℂ) z := by
    intro z
    rw [hvdef, conjWirtingerDeriv_smul_apply
      ((contDiff_annCutC χ).differentiable (by simp)).differentiableAt
      (hL.differentiable (by simp)).differentiableAt,
      hfc.conjWirtingerDeriv_cauchyTransform (hf.of_le (by simp)) z, smul_eq_mul, smul_eq_mul]
    congr 1
    by_cases hz : f z = 0
    · simp [hz]
    · have hzb : z ∈ ball c χ.rIn := hfs (subset_tsupport _ hz)
      simp [annCutC, χ.one_of_mem_closedBall (ball_subset_closedBall hzb)]
  have hg : ∀ z, (f + ((Real.pi : ℂ)⁻¹) • G) z = conjWirtingerDeriv v z 1 := by
    intro z
    rw [hdv, add_apply, smul_apply, hGz, cauchyTransform_apply, smul_eq_mul, smul_eq_mul]
    simp only [smul_eq_mul]
    ring
  have h0 := hℓ v hv hvs hvU _ hg
  rw [map_add, map_smul, smul_eq_mul, hℓG] at h0
  have hint : ∫ z, annDensity ℓ χ z * f z = -((Real.pi : ℂ)⁻¹) * ∫ w, f w * ℓ (K w) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [annDensity, hKdef]
    ring
  rw [hint]
  linear_combination h0

#print axioms differentiableOn_annDensity
#print axioms annihilator_eq_integral_of_contDiff

end PLaplaceGenus
