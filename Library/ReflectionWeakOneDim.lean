import NormalReflection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter Set MeasureTheory
open scoped Topology
namespace PLaplaceGenus

/-- One-dimensional interface integration by parts: matching values cancel
the two boundary terms. The derivative may jump at the origin. -/
theorem piecewise_smooth_weak_derivative_one_dim (f g φ : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hmatch : f 0 = g 0) :
    (∫ x, ((Ioi (0 : ℝ)).piecewise f g x) * deriv φ x) =
      -(∫ x, ((Ioi (0 : ℝ)).piecewise (deriv f) (deriv g) x) * φ x) := by
  classical
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hfp : Integrable (f * deriv φ) volume :=
    (hf.continuous.mul hφ'.continuous).integrable_of_hasCompactSupport hcφ.deriv.mul_left
  have hgp : Integrable (g * deriv φ) volume :=
    (hg.continuous.mul hφ'.continuous).integrable_of_hasCompactSupport hcφ.deriv.mul_left
  have hf'φ : Integrable (deriv f * φ) volume :=
    (hf'.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hg'φ : Integrable (deriv g * φ) volume :=
    (hg'.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hF : ContDiff ℝ 1 (f * φ) := (hf.mul hφ).of_le (by simp)
  have hG : ContDiff ℝ 1 (g * φ) := (hg.mul hφ).of_le (by simp)
  have hFder : deriv (f * φ) = deriv f * φ + f * deriv φ := by
    funext x
    exact deriv_mul ((hf.differentiable (by simp)) x) ((hφ.differentiable (by simp)) x)
  have hGder : deriv (g * φ) = deriv g * φ + g * deriv φ := by
    funext x
    exact deriv_mul ((hg.differentiable (by simp)) x) ((hφ.differentiable (by simp)) x)
  have hp := hcφ.mul_left.integral_Ioi_deriv_eq hF 0
  rw [hFder] at hp
  simp only [Pi.add_apply] at hp
  rw [integral_add hf'φ.integrableOn hfp.integrableOn] at hp
  have hn := hcφ.mul_left.integral_Iic_deriv_eq hG 0
  rw [hGder] at hn
  simp only [Pi.add_apply] at hn
  rw [integral_add hg'φ.integrableOn hgp.integrableOn] at hn
  have hpaste₁ : Integrable ((Ioi (0 : ℝ)).piecewise (f * deriv φ) (g * deriv φ)) volume :=
    Integrable.piecewise measurableSet_Ioi.nullMeasurableSet hfp.integrableOn hgp.integrableOn
  have hpaste₂ : Integrable ((Ioi (0 : ℝ)).piecewise (deriv f * φ) (deriv g * φ)) volume :=
    Integrable.piecewise measurableSet_Ioi.nullMeasurableSet hf'φ.integrableOn hg'φ.integrableOn
  have hs₁ := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hpaste₁
  have hs₂ := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hpaste₂
  have hsimpl₁ : (∫ x in Ioi (0 : ℝ), (Ioi (0 : ℝ)).piecewise (f * deriv φ) (g * deriv φ) x) = ∫ x in Ioi (0 : ℝ), (f * deriv φ) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hsimpl₂ : (∫ x in (Ioi (0 : ℝ))ᶜ, (Ioi (0 : ℝ)).piecewise (f * deriv φ) (g * deriv φ) x) = ∫ x in Iic (0 : ℝ), (g * deriv φ) x := by
    rw [compl_Ioi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    apply Set.piecewise_eq_of_notMem
    change x ≤ 0 at hx
    exact not_lt_of_ge hx
  have hsimpl₃ : (∫ x in Ioi (0 : ℝ), (Ioi (0 : ℝ)).piecewise (deriv f * φ) (deriv g * φ) x) = ∫ x in Ioi (0 : ℝ), (deriv f * φ) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hsimpl₄ : (∫ x in (Ioi (0 : ℝ))ᶜ, (Ioi (0 : ℝ)).piecewise (deriv f * φ) (deriv g * φ) x) = ∫ x in Iic (0 : ℝ), (deriv g * φ) x := by
    rw [compl_Ioi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    apply Set.piecewise_eq_of_notMem
    change x ≤ 0 at hx
    exact not_lt_of_ge hx
  rw [hsimpl₁, hsimpl₂] at hs₁
  rw [hsimpl₃, hsimpl₄] at hs₂
  have he₁ : (fun x => ((Ioi (0 : ℝ)).piecewise f g x) * deriv φ x) = (Ioi (0 : ℝ)).piecewise (f * deriv φ) (g * deriv φ) := by
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
  have he₂ : (fun x => ((Ioi (0 : ℝ)).piecewise (deriv f) (deriv g) x) * φ x) = (Ioi (0 : ℝ)).piecewise (deriv f * φ) (deriv g * φ) := by
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
  rw [he₁, he₂, ← hs₁, ← hs₂]
  simp only [Pi.mul_apply] at hp hn ⊢
  rw [hmatch] at hp
  linarith

/-- Along every normal line, the actual 3,-2 extension has the stated
piecewise second weak derivative, with no delta at the interface. -/
theorem normalReflection_slice_weak_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : E)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    let f : ℝ → ℝ := fun t => u (t,x)
    let g : ℝ → ℝ := fun t => normalReflectedBranch u (t,x)
    (∫ t, deriv (fun s => normalReflection u (s,x)) t * deriv φ t) =
      -(∫ t, (Ioi (0 : ℝ)).piecewise (deriv (deriv f)) (deriv (deriv g)) t * φ t) := by
  classical
  intro f g
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hu.comp (contDiff_id.prodMk contDiff_const)
  have hbranch : ContDiff ℝ (⊤ : ℕ∞) (normalReflectedBranch u) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => 3 * u (normalScale E (-1) z) - 2 * u (normalScale E (-2) z))
    exact (contDiff_const.mul (hu.comp (normalScale E (-1)).contDiff)).sub
      (contDiff_const.mul (hu.comp (normalScale E (-2)).contDiff))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hbranch.comp (contDiff_id.prodMk contDiff_const)
  have hj := (normalReflectedBranch_first_jet u hu x).2
  have hnormal (v : ℝ × E → ℝ) (hv : DifferentiableAt ℝ v (0,x)) :
      deriv (fun t => v (t,x)) 0 = fderiv ℝ v (0,x) (1,0) := by
    have hline : HasFDerivAt (fun t : ℝ => (t,x))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const x (0 : ℝ))
    have hh := (hv.hasFDerivAt.comp 0 hline).hasDerivAt.deriv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using hh
  have hmatch : deriv f 0 = deriv g 0 := by
    rw [hnormal u ((hu.differentiable (by simp)) (0,x)),
      hnormal (normalReflectedBranch u) ((hbranch.differentiable (by simp)) (0,x)), hj]
  have hweak := piecewise_smooth_weak_derivative_one_dim (deriv f) (deriv g) φ
    (contDiff_infty_iff_deriv.mp hf).2 (contDiff_infty_iff_deriv.mp hg).2 hφ hcφ hmatch
  have hae : (fun t => deriv (fun s => normalReflection u (s,x)) t) =ᵐ[volume]
      (Ioi (0 : ℝ)).piecewise (deriv f) (deriv g) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using (measure_singleton (0 : ℝ))
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with hn | hp
    · have he : (fun s => normalReflection u (s,x)) =ᶠ[𝓝 t] g := by
        filter_upwards [Iio_mem_nhds hn] with s hs
        have hs' : s < 0 := hs
        simp [normalReflection, g, not_le_of_gt hs']
      rw [he.deriv_eq]
      exact (Set.piecewise_eq_of_notMem _ _ _ (not_lt_of_ge hn.le)).symm
    · have he : (fun s => normalReflection u (s,x)) =ᶠ[𝓝 t] f := by
        filter_upwards [Ioi_mem_nhds hp] with s hs
        have hs' : 0 < s := hs
        simp [normalReflection, f, le_of_lt hs']
      rw [he.deriv_eq]
      exact (Set.piecewise_eq_of_mem _ _ _ hp).symm
  have hint : (∫ t, deriv (fun s => normalReflection u (s,x)) t * deriv φ t) =
      ∫ t, (Ioi (0 : ℝ)).piecewise (deriv f) (deriv g) t * deriv φ t := by
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    rw [ht]
  rw [hint]
  exact hweak

#print axioms normalReflection_slice_weak_second
#print axioms piecewise_smooth_weak_derivative_one_dim
end PLaplaceGenus
