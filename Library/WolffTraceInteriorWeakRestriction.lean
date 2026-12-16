import WolffTraceInteriorTestExtension
import WolffIntrinsicFluxSubdomain

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace PLaplaceGenus.Wolff

local notation "I" => 𝓡∂ 2
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

omit [T2Space N] [MeasurableSpace N] [BorelSpace N] in
private theorem mfderiv_apply_eq_zero_of_notMem_tsupport
    {f : N → ℝ} {x : N} (hx : x ∉ tsupport f) (v : TangentSpace I x) :
    (show ℝ from Dₘ f x v) = 0 := by
  have hEq : f =ᶠ[nhds x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport (f := f)).isOpen_compl.mem_nhds (show x ∈ (tsupport f)ᶜ from hx)] with y hy
    by_contra h
    exact hy (subset_tsupport _ h)
  have hD : Dₘ f x = Dₘ (fun _ : N => (0 : ℝ)) x := hEq.mfderiv_eq
  rw [mfderiv_const] at hD
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) hD

/-- Transfer the intrinsic smooth-test law from the solving surface to the
smaller trace surface via its open interior inclusion. The volume and the
tangent flux are transported with their actual, common measures. -/
theorem intrinsic_weak_restrict_openSurface
    (e : OpenPartialHomeomorph M N) (hForward : ContMDiffOn I I ∞ e e.source)
    (hInv : ContMDiffOn I I ∞ e.symm e.target)
    (μ : Measure M) (ν : Measure N) (D : Set N) (hD : e.target ⊆ D)
    (hArea : Measure.map e (μ.restrict e.source) = ν.restrict e.target)
    (V : ∀ x : M, TangentSpace I x) (W : ∀ y : N, TangentSpace I y)
    (hFlux : ∀ᵐ x ∂μ.restrict e.source, mfderiv I I e x (V x) = W (e x))
    (hInt : ∀ ψ : SurfaceCompactSmoothTests D,
      Integrable (fun y => (show ℝ from Dₘ ψ.val y (W y))) ν)
    (hWeak : ∀ ψ : SurfaceCompactSmoothTests D, (∫ y, (show ℝ from Dₘ ψ.val y (W y)) ∂ν) = 0)
    (φ : SurfaceCompactSmoothTests e.source) :
    IntegrableOn (fun x => (show ℝ from Dₘ φ.val x (V x))) e.source μ ∧
      (∫ x in e.source, (show ℝ from Dₘ φ.val x (V x)) ∂μ) = 0 := by
  obtain ⟨ψ, hSupp, hψ⟩ := exists_compactSmoothTest_extend_openSurface e hInv hD φ
  let J : N → ℝ := fun y => Dₘ ψ.val y (W y)
  have hJ : Integrable J ν := hInt ψ
  have hJEq : ν.restrict e.target = Measure.map e (μ.restrict e.source) := hArea.symm
  have haemeas : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hRead : (fun x => (show ℝ from Dₘ φ.val x (V x))) =ᵐ[μ.restrict e.source] J ∘ e := by
    filter_upwards [ae_restrict_mem (μ := μ) e.open_source.measurableSet, hFlux] with x hx hV
    have hφ : φ.val =ᶠ[nhds x] ψ.val ∘ e := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      have he := hψ (e.map_source hy)
      simpa only [comp_apply, e.left_inv hy] using he.symm
    have hF := ((hForward x hx).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hP := ((ψ.property.1) (e x)).mdifferentiableAt (by simp)
    have hDeriv : Dₘ φ.val x = (Dₘ ψ.val (e x)).comp (mfderiv I I e x) :=
      hφ.mfderiv_eq.trans (mfderiv_comp x hP hF)
    have hEq := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (V x)) hDeriv
    change (show ℝ from Dₘ φ.val x (V x)) = (show ℝ from Dₘ ψ.val (e x) (W (e x)))
    exact hEq.trans (congrArg (fun v : TangentSpace I (e x) => (show ℝ from Dₘ ψ.val (e x) v)) hV)
  have hLocal : Integrable J (Measure.map e (μ.restrict e.source)) := by
    rw [hArea]
    exact hJ.mono_measure Measure.restrict_le_self
  refine ⟨(hLocal.comp_aemeasurable haemeas).congr hRead.symm, ?_⟩
  calc
    _ = ∫ x in e.source, J (e x) ∂μ := integral_congr_ae hRead
    _ = ∫ y in e.target, J y ∂ν := by
      rw [hJEq]
      apply (integral_map haemeas ?_).symm
      rw [hArea]
      exact hJ.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    _ = ∫ y, J y ∂ν := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      exact Eventually.of_forall fun y hy =>
        mfderiv_apply_eq_zero_of_notMem_tsupport (fun h => hy (hSupp h)) (W y)
    _ = 0 := hWeak ψ

#print axioms intrinsic_weak_restrict_openSurface
end PLaplaceGenus.Wolff
