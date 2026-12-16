import AnnihilatorWeyl
import PortMathlibSmoothApprox
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Annihilators of `∂̄`: extension of the density representation to continuous tests

`ℓ f = ∫ a f` for every bounded continuous `f` with `tsupport f ⊆ ball c χ.rIn`, by uniform
approximation with smooth functions cut off inside the disk.
-/

open MeasureTheory Set Metric Function Filter Topology Complex TauCeti
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace PLaplaceGenus

variable {c : ℂ}

/-- **(iii) Representation for continuous tests on a disk.** -/
theorem annihilator_eq_integral (ℓ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ) {U : Set ℂ}
    (hℓ : ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      ∀ g : ℂ →ᵇ ℂ, (∀ z, g z = conjWirtingerDeriv v z 1) → ℓ g = 0)
    (χ : ContDiffBump c) (hχU : closedBall c χ.rOut ⊆ U)
    (f : ℂ →ᵇ ℂ) (hfs : tsupport f ⊆ ball c χ.rIn) :
    ℓ f = ∫ z, annDensity ℓ χ z * f z := by
  set a := annDensity ℓ χ with hadef
  have ha : ContinuousOn a (ball c χ.rIn) := (differentiableOn_annDensity ℓ χ).continuousOn
  obtain ⟨r₀, hr₀, hsub⟩ := exists_lt_subset_ball (isClosed_tsupport f) hfs
  set r₁ := max r₀ (χ.rIn / 2) with hr₁
  have hr₁pos : 0 < r₁ := lt_max_of_lt_right (half_pos χ.rIn_pos)
  have hr₁lt : r₁ < χ.rIn := max_lt hr₀ (half_lt_self χ.rIn_pos)
  have hsub₁ : tsupport f ⊆ ball c r₁ := hsub.trans (ball_subset_ball (le_max_left _ _))
  let θ : ContDiffBump c := ⟨r₁, (r₁ + χ.rIn) / 2, hr₁pos, by linarith⟩
  have hθout : θ.rOut < χ.rIn := by show (r₁ + χ.rIn) / 2 < χ.rIn; linarith
  set S := closedBall c θ.rOut with hSdef
  have hSball : S ⊆ ball c χ.rIn := closedBall_subset_ball hθout
  have hSc : IsCompact S := isCompact_closedBall c θ.rOut
  have haS : IntegrableOn (fun z => ‖a z‖) S := (ha.mono hSball).norm.integrableOn_compact hSc
  set M := ∫ z in S, ‖a z‖ with hMdef
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_closedBall fun _ _ => norm_nonneg _
  -- integrability of `a * g` for continuous `g` supported in `S`
  have hint : ∀ g : ℂ → ℂ, Continuous g → (∀ z, z ∉ S → g z = 0) →
      Integrable (fun z => a z * g z) := by
    intro g hg hgS
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (((ha.mono hSball).mul hg.continuousOn).integrableOn_compact hSc) fun z hz => ?_
    simp [hgS z hz]
  have hr₁S : ball c r₁ ⊆ S := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by show r₁ ≤ (r₁ + χ.rIn) / 2; linarith))
  have hfS : ∀ z, z ∉ S → f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h =>
    hz (hr₁S (hsub₁ h))
  have hθf : ∀ z, ((θ z : ℝ) : ℂ) * f z = f z := by
    intro z
    by_cases hz : f z = 0
    · simp [hz]
    · have hzb : z ∈ ball c r₁ := hsub₁ (subset_tsupport _ hz)
      rw [θ.one_of_mem_closedBall (ball_subset_closedBall hzb)]
      simp
  have hfu : UniformContinuous (f : ℂ → ℂ) := by
    have hfc : HasCompactSupport (f : ℂ → ℂ) :=
      IsCompact.of_isClosed_subset hSc (isClosed_tsupport _) (hsub₁.trans hr₁S)
    exact f.continuous.uniformContinuous_of_tendsto_cocompact hfc.is_zero_at_infty
  apply eq_of_forall_dist_le
  intro ε hε
  set ε' := ε / (‖ℓ‖ + M + 1) with hε'
  have hε'pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨g, hg, hgf⟩ := hfu.exists_contDiff_dist_le hε'pos
  set h : ℂ → ℂ := fun z => ((θ z : ℝ) : ℂ) * g z with hhdef
  have hθc : ContDiff ℝ ∞ (fun z => ((θ z : ℝ) : ℂ)) := ofRealCLM.contDiff.comp θ.contDiff
  have hh : ContDiff ℝ ∞ h := hθc.mul hg
  have hhS : ∀ z, z ∉ S → h z = 0 := by
    intro z hz
    have : θ z = 0 := by
      exact image_eq_zero_of_notMem_tsupport (by rw [θ.tsupport_eq]; exact hz)
    simp [hhdef, this]
  have hhts : tsupport h ⊆ S := closure_minimal (fun z hz => by
    by_contra h'; exact hz (hhS z h')) isClosed_closedBall
  have hhc : HasCompactSupport h := IsCompact.of_isClosed_subset hSc (isClosed_tsupport _) hhts
  set hB := annBCF h hh.continuous hhc with hBdef
  have hdiff : ∀ z, ‖h z - f z‖ ≤ ε' := by
    intro z
    rw [show h z - f z = ((θ z : ℝ) : ℂ) * (g z - f z) by rw [mul_sub, hθf z]]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg θ.nonneg]
    have h1 : ‖g z - f z‖ ≤ ε' := by rw [← dist_eq_norm]; exact (hgf z).le
    calc θ z * ‖g z - f z‖ ≤ 1 * ε' :=
          mul_le_mul θ.le_one h1 (norm_nonneg _) zero_le_one
      _ = ε' := one_mul _
  have hrep : ℓ hB = ∫ z, a z * hB z :=
    annihilator_eq_integral_of_contDiff ℓ hℓ χ hχU hB hh (hhts.trans hSball)
  have hnormB : ‖hB - f‖ ≤ ε' := by
    rw [BoundedContinuousFunction.norm_le hε'pos.le]
    intro z
    exact hdiff z
  have h1 : ‖ℓ hB - ℓ f‖ ≤ ‖ℓ‖ * ε' := by
    rw [← map_sub]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnormB (norm_nonneg _))
  have hia : Integrable (fun z => a z * f z) := hint f f.continuous hfS
  have hib : Integrable (fun z => a z * h z) := hint h hh.continuous hhS
  have h2 : ‖(∫ z, a z * h z) - ∫ z, a z * f z‖ ≤ M * ε' := by
    rw [← integral_sub hib hia]
    have hbound : Integrable (S.indicator fun z => ‖a z‖ * ε') :=
      IntegrableOn.integrable_indicator
        (show IntegrableOn (fun z => ‖a z‖ * ε') S volume from haS.mul_const ε')
        measurableSet_closedBall
    refine (norm_integral_le_of_norm_le hbound (ae_of_all _ fun z => ?_)).trans_eq ?_
    · by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, ← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hdiff z) (norm_nonneg _)
      · rw [indicator_of_notMem hz, hhS z hz, hfS z hz]
        simp
    · rw [integral_indicator measurableSet_closedBall, integral_mul_const]
  have hhB : ∀ z, hB z = h z := fun z => rfl
  simp only [hhB] at hrep
  rw [dist_eq_norm]
  calc ‖ℓ f - ∫ z, a z * f z‖
      = ‖(ℓ f - ℓ hB) + ((∫ z, a z * h z) - ∫ z, a z * f z)‖ := by rw [hrep]; ring_nf
    _ ≤ ‖ℓ f - ℓ hB‖ + ‖(∫ z, a z * h z) - ∫ z, a z * f z‖ := norm_add_le _ _
    _ ≤ ‖ℓ‖ * ε' + M * ε' := by
        rw [norm_sub_rev]; exact add_le_add h1 h2
    _ ≤ ε := by
        rw [hε', ← add_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg ℓ]

#print axioms annihilator_eq_integral

end PLaplaceGenus
