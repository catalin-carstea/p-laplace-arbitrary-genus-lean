import ReflectionWeakOneDim
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set MeasureTheory
open scoped Topology
namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First derivative in the normal coordinate. -/
noncomputable def normalDeriv (u : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  fderiv ℝ u z (1,0)

lemma normalDeriv_slice (u : ℝ × E → ℝ) (z : ℝ × E) (hu : DifferentiableAt ℝ u z) :
    normalDeriv u z = deriv (fun t => u (t,z.2)) z.1 := by
  have hline : HasFDerivAt (fun t : ℝ => (t,z.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hh := (hu.hasFDerivAt.comp z.1 hline).hasDerivAt.deriv
  dsimp [normalDeriv]
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at hh
  exact hh.symm

lemma normalDeriv_smooth (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (normalDeriv u) := by
  have h := hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  change ContDiff ℝ (⊤ : ℕ∞) (fun z => (fderiv ℝ u z) (1,0))
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using (ContinuousLinearMap.apply ℝ ℝ (1,0)).contDiff.comp h

lemma normalDeriv_continuous (u : ℝ × E → ℝ) (hu : ContDiff ℝ 1 u) : Continuous (normalDeriv u) := by
  have h := (hu.fderiv_right (m := 0) (by simp)).continuous
  change Continuous (fun z => (fderiv ℝ u z) (1,0))
  exact (ContinuousLinearMap.apply ℝ ℝ (1,0)).continuous.comp h

omit [NormedSpace ℝ E] in
lemma compactSupport_normal_slice (φ : ℝ × E → ℝ) (hφ : HasCompactSupport φ) (x : E) :
    HasCompactSupport (fun t => φ (t,x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.image continuous_fst)
  intro t ht
  exact ⟨(t,x), subset_closure ht, rfl⟩

section Haar
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- A continuous piecewise-smooth function has the piecewise normal weak
derivative on a flat product, with no interface contribution. -/
theorem paste_weak_normal_derivative (f g φ : ℝ × E → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hmatch : ∀ x : E, f (0,x) = g (0,x)) :
    (∫ z, ({z : ℝ × E | 0 < z.1}.piecewise f g z) * normalDeriv φ z ∂(volume.prod ν)) =
      -(∫ z, ({z : ℝ × E | 0 < z.1}.piecewise (normalDeriv f) (normalDeriv g) z) * φ z ∂(volume.prod ν)) := by
  classical
  let S : Set (ℝ × E) := {z | 0 < z.1}
  let F : ℝ × E → ℝ := fun z => S.piecewise f g z * normalDeriv φ z
  let G : ℝ × E → ℝ := fun z => S.piecewise (normalDeriv f) (normalDeriv g) z * φ z
  have hS : MeasurableSet S := isOpen_lt continuous_const continuous_fst |>.measurableSet
  have hφ' := normalDeriv_smooth φ hφ
  have hcf' : HasCompactSupport (normalDeriv φ) := hcφ.fderiv_apply ℝ (1,0)
  have hfp : Integrable (f * normalDeriv φ) (volume.prod ν) :=
    (hf.continuous.mul hφ'.continuous).integrable_of_hasCompactSupport hcf'.mul_left
  have hgp : Integrable (g * normalDeriv φ) (volume.prod ν) :=
    (hg.continuous.mul hφ'.continuous).integrable_of_hasCompactSupport hcf'.mul_left
  have hfd : Integrable (normalDeriv f * φ) (volume.prod ν) :=
    ((normalDeriv_smooth f hf).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hgd : Integrable (normalDeriv g * φ) (volume.prod ν) :=
    ((normalDeriv_smooth g hg).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hF : Integrable F (volume.prod ν) := by
    have he : F = S.piecewise (f * normalDeriv φ) (g * normalDeriv φ) := by
      funext z
      by_cases hz : z ∈ S <;> simp [F, hz]
    rw [he]
    exact Integrable.piecewise hS.nullMeasurableSet hfp.integrableOn hgp.integrableOn
  have hG : Integrable G (volume.prod ν) := by
    have he : G = S.piecewise (normalDeriv f * φ) (normalDeriv g * φ) := by
      funext z
      by_cases hz : z ∈ S <;> simp [G, hz]
    rw [he]
    exact Integrable.piecewise hS.nullMeasurableSet hfd.integrableOn hgd.integrableOn
  change (∫ z, F z ∂(volume.prod ν)) = -(∫ z, G z ∂(volume.prod ν))
  rw [integral_prod_symm F hF, integral_prod_symm G hG, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hfx : ContDiff ℝ (⊤ : ℕ∞) (fun t => f (t,x)) := hf.comp (contDiff_id.prodMk contDiff_const)
  have hgx : ContDiff ℝ (⊤ : ℕ∞) (fun t => g (t,x)) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hφx : ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (t,x)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hs := piecewise_smooth_weak_derivative_one_dim (fun t => f (t,x)) (fun t => g (t,x))
    (fun t => φ (t,x)) hfx hgx hφx (compactSupport_normal_slice φ hcφ x) (hmatch x)
  have hn (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (t : ℝ) :
      normalDeriv u (t,x) = deriv (fun s => u (s,x)) t :=
    normalDeriv_slice u (t,x) ((hu.differentiable (by simp)) (t,x))
  have hFeq : (fun t => F (t,x)) = fun t => (Ioi (0 : ℝ)).piecewise (fun t => f (t,x)) (fun t => g (t,x)) t * deriv (fun s => φ (s,x)) t := by
    funext t
    by_cases ht : 0 < t <;> simp [F, S, ht, hn φ hφ]
  have hGeq : (fun t => G (t,x)) = fun t => (Ioi (0 : ℝ)).piecewise
      (deriv (fun s => f (s,x))) (deriv (fun s => g (s,x))) t * φ (t,x) := by
    funext t
    by_cases ht : 0 < t <;> simp [G, S, ht, hn f hf, hn g hg]
  rw [hFeq, hGeq]
  exact hs

#print axioms paste_weak_normal_derivative

/-- A first derivative in an arbitrary ambient direction. -/
noncomputable def directionalDeriv (d : ℝ × E) (u : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  fderiv ℝ u z d

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma directionalDeriv_smooth (d : ℝ × E) (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (directionalDeriv d u) := by
  have h := hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  change ContDiff ℝ (⊤ : ℕ∞) (fun z => (fderiv ℝ u z) d)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem normalReflection_directional_piecewise (u : ℝ × E → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (d : ℝ × E) :
    directionalDeriv d (normalReflection u) =
      {z : ℝ × E | 0 < z.1}.piecewise (directionalDeriv d u) (directionalDeriv d (normalReflectedBranch u)) := by
  classical
  funext z
  by_cases hp : 0 < z.1
  · have he := (normalReflection_classical_derivatives_off_interface u z).1 hp
    simp [Set.piecewise, hp, directionalDeriv, he.1]
  · have hz : z.1 ≤ 0 := le_of_not_gt hp
    by_cases hn : z.1 < 0
    · have he := (normalReflection_classical_derivatives_off_interface u z).2 hn
      simp [Set.piecewise, hp, directionalDeriv, he.1]
    · have h0 : z.1 = 0 := le_antisymm hz (le_of_not_gt hn)
      obtain ⟨t,x⟩ := z
      dsimp at h0
      subst t
      simp [Set.piecewise, directionalDeriv, normalReflection_fderiv_interface u hu x,
        (normalReflectedBranch_first_jet u hu x).2]

/-- The normal weak derivative of every first directional derivative is the
piecewise classical mixed second derivative, with no interface measure. -/
theorem normalReflection_weak_mixed_normal (u φ : ℝ × E → ℝ) (d : ℝ × E)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    (∫ z, directionalDeriv d (normalReflection u) z * normalDeriv φ z ∂(volume.prod ν)) =
      -(∫ z, ({z : ℝ × E | 0 < z.1}.piecewise
        (normalDeriv (directionalDeriv d u))
        (normalDeriv (directionalDeriv d (normalReflectedBranch u))) z) * φ z ∂(volume.prod ν)) := by
  have hbranch : ContDiff ℝ (⊤ : ℕ∞) (normalReflectedBranch u) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => 3 * u (normalScale E (-1) z) - 2 * u (normalScale E (-2) z))
    exact (contDiff_const.mul (hu.comp (normalScale E (-1)).contDiff)).sub
      (contDiff_const.mul (hu.comp (normalScale E (-2)).contDiff))
  have hmatch (x : E) : directionalDeriv d u (0,x) = directionalDeriv d (normalReflectedBranch u) (0,x) := by
    dsimp [directionalDeriv]
    rw [(normalReflectedBranch_first_jet u hu x).2]
  rw [normalReflection_directional_piecewise u hu d]
  exact paste_weak_normal_derivative (directionalDeriv d u) (directionalDeriv d (normalReflectedBranch u)) φ
    (directionalDeriv_smooth d u hu) (directionalDeriv_smooth d _ hbranch) hφ hcφ hmatch

#print axioms normalReflection_weak_mixed_normal
#print axioms normalReflection_directional_piecewise

/-- The global distributional normal second derivative of the reflected
extension is the piecewise classical derivative, without an interface term. -/
theorem normalReflection_weak_normal_second (u φ : ℝ × E → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    (∫ z, normalDeriv (normalReflection u) z * normalDeriv φ z ∂(volume.prod ν)) =
      -(∫ z, ({z : ℝ × E | 0 < z.1}.piecewise
        (normalDeriv (normalDeriv u)) (normalDeriv (normalDeriv (normalReflectedBranch u))) z) * φ z ∂(volume.prod ν)) := by
  classical
  let S : Set (ℝ × E) := {z | 0 < z.1}
  let P := normalDeriv (normalDeriv u)
  let N := normalDeriv (normalDeriv (normalReflectedBranch u))
  let F : ℝ × E → ℝ := fun z => normalDeriv (normalReflection u) z * normalDeriv φ z
  let G : ℝ × E → ℝ := fun z => S.piecewise P N z * φ z
  have hR : ContDiff ℝ 1 (normalReflection u) := normalReflection_contDiff_one u hu
  have hbranch : ContDiff ℝ (⊤ : ℕ∞) (normalReflectedBranch u) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => 3 * u (normalScale E (-1) z) - 2 * u (normalScale E (-2) z))
    exact (contDiff_const.mul (hu.comp (normalScale E (-1)).contDiff)).sub
      (contDiff_const.mul (hu.comp (normalScale E (-2)).contDiff))
  have hP : Continuous P := (normalDeriv_smooth (normalDeriv u) (normalDeriv_smooth u hu)).continuous
  have hN : Continuous N := (normalDeriv_smooth (normalDeriv (normalReflectedBranch u)) (normalDeriv_smooth _ hbranch)).continuous
  have hF : Integrable F (volume.prod ν) := by
    have hcont : Continuous F := (normalDeriv_continuous _ hR).mul (normalDeriv_smooth φ hφ).continuous
    have hc : HasCompactSupport F := (hcφ.fderiv_apply ℝ (1,0)).mul_left
    exact hcont.integrable_of_hasCompactSupport hc
  have hPφ : Integrable (P * φ) (volume.prod ν) :=
    (hP.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hNφ : Integrable (N * φ) (volume.prod ν) :=
    (hN.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hS : MeasurableSet S := isOpen_lt continuous_const continuous_fst |>.measurableSet
  have hG : Integrable G (volume.prod ν) := by
    have he : G = S.piecewise (P * φ) (N * φ) := by
      funext z
      by_cases hz : z ∈ S <;> simp [G, hz]
    rw [he]
    exact Integrable.piecewise hS.nullMeasurableSet hPφ.integrableOn hNφ.integrableOn
  change (∫ z, F z ∂(volume.prod ν)) = -(∫ z, G z ∂(volume.prod ν))
  rw [integral_prod_symm F hF, integral_prod_symm G hG, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hφx : ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (t,x)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hs := normalReflection_slice_weak_second u hu x (fun t => φ (t,x)) hφx (compactSupport_normal_slice φ hcφ x)
  have hRnormal (t : ℝ) : normalDeriv (normalReflection u) (t,x) = deriv (fun s => normalReflection u (s,x)) t :=
    normalDeriv_slice _ _ ((hR.differentiable (by simp)) (t,x))
  have hφnormal (t : ℝ) : normalDeriv φ (t,x) = deriv (fun s => φ (s,x)) t :=
    normalDeriv_slice _ _ ((hφ.differentiable (by simp)) (t,x))
  have hPnormal (t : ℝ) : P (t,x) = deriv (deriv (fun s => u (s,x))) t := by
    have h1 := normalDeriv_slice (normalDeriv u) (t,x) (((normalDeriv_smooth u hu).differentiable (by simp)) (t,x))
    have he : (fun s => normalDeriv u (s,x)) = deriv (fun s => u (s,x)) := by
      funext s
      exact normalDeriv_slice u (s,x) ((hu.differentiable (by simp)) (s,x))
    rw [he] at h1
    exact h1
  have hNnormal (t : ℝ) : N (t,x) = deriv (deriv (fun s => normalReflectedBranch u (s,x))) t := by
    have h1 := normalDeriv_slice (normalDeriv (normalReflectedBranch u)) (t,x)
      (((normalDeriv_smooth _ hbranch).differentiable (by simp)) (t,x))
    have he : (fun s => normalDeriv (normalReflectedBranch u) (s,x)) = deriv (fun s => normalReflectedBranch u (s,x)) := by
      funext s
      exact normalDeriv_slice _ (s,x) ((hbranch.differentiable (by simp)) (s,x))
    rw [he] at h1
    exact h1
  have hFeq : (fun t => F (t,x)) = fun t => deriv (fun s => normalReflection u (s,x)) t * deriv (fun s => φ (s,x)) t := by
    funext t
    exact congrArg₂ (· * ·) (hRnormal t) (hφnormal t)
  have hGeq : (fun t => G (t,x)) = fun t => (Ioi (0 : ℝ)).piecewise
      (deriv (deriv (fun s => u (s,x)))) (deriv (deriv (fun s => normalReflectedBranch u (s,x)))) t * φ (t,x) := by
    funext t
    by_cases ht : 0 < t <;> simp [G, S, ht, hPnormal, hNnormal]
  rw [hFeq, hGeq]
  exact hs

end Haar

#print axioms normalReflection_weak_normal_second
#print axioms normalDeriv_slice
#print axioms normalDeriv_smooth
#print axioms compactSupport_normal_slice
end PLaplaceGenus
