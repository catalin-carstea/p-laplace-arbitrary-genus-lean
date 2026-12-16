import SurfaceDevelopingChartTranspose
import WolffRestrictedPairing

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  {D₁ D : Set M} (hsub : D₁ ⊆ D)
  (h₁ : D₁ ⊆ (𝓡∂ 2).interior M) (h₂ : D ⊆ (𝓡∂ 2).interior M)
  (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
  (ha : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a i j))
  (hb : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (b i))
  (hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d)

private def widenSurfaceTest (f : SurfaceCompactSmoothTests D₁) :
    SurfaceCompactSmoothTests D :=
  ⟨f.val, f.prop.1, f.prop.2.1, f.prop.2.2.trans hsub⟩

omit [MeasurableSpace M] in
private theorem transposeEnd_val
    {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)
    (f : SurfaceCompactSmoothTests O) (x : M) :
    (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd f).val x =
      (∑ i, ∑ j, surfaceDevelopingDualDerivative κ j
        (surfaceDevelopingDualDerivative κ i (fun y => a i j y * f.val y)) x) -
        (∑ j, surfaceDevelopingDualDerivative κ j (fun y => b j y * f.val y) x) +
        d x * f.val x := by
  let eval : SurfaceCompactSmoothTests O →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) x).comp (SurfaceCompactSmoothTests O).subtype
  change eval (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd f) = _
  dsimp only [surfaceDevelopingTransposeEnd]
  rw [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum, map_sum]
  simp only [LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  rfl

omit [MeasurableSpace M] in
private theorem transposeEnd_widen_val (f : SurfaceCompactSmoothTests D₁) :
    (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm h₂ a b d ha hb hd
      (widenSurfaceTest hsub f)).val =
      (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm h₁ a b d ha hb hd f).val := by
  ext x
  rw [transposeEnd_val, transposeEnd_val]
  rfl

/-- A distributional right-inverse identity on the larger set restricts to
the smaller set with the same physical operator and supported tests. -/
theorem surfaceDeveloping_distributionalIdentity_restrict
    {μ : Measure M} (hD : MeasurableSet D)
    (w F : Lp ℝ 2 (μ.restrict D)) (h : ℝ)
    (hDist : let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm h₂ a b d ha hb hd
      ∀ f : SurfaceCompactSmoothTests D,
        (∫ x, (w : M → ℝ) x * ((h ^ 2) • P f).val x ∂(μ.restrict D)) =
          ∫ x, (F : M → ℝ) x * f.val x ∂(μ.restrict D)) :
    let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm h₁ a b d ha hb hd
    let R := lpMeasureRestrictionL (Measure.restrict_mono_set μ hsub)
    ∀ f : SurfaceCompactSmoothTests D₁,
      (∫ x, (R w : M → ℝ) x * ((h ^ 2) • P f).val x ∂(μ.restrict D₁)) =
        ∫ x, (R F : M → ℝ) x * f.val x ∂(μ.restrict D₁) := by
  intro P R f
  have hf : ∀ x ∉ D₁, f.val x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (fun hx' => hx (f.prop.2.2 hx'))
  have hPf : tsupport (P f).val ⊆ D₁ :=
    (tsupport_surfaceDevelopingTransposeEnd_subset c hc hcover κ hκ hImm h₁
      a b d ha hb hd f).trans f.prop.2.2
  have hφ : ∀ x ∉ D₁, ((h ^ 2) • P f).val x = 0 := fun x hx => by
    change h ^ 2 * (P f).val x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hPf ht)), mul_zero]
  calc
    _ = ∫ x, (w : M → ℝ) x * ((h ^ 2) • P f).val x ∂(μ.restrict D) :=
      lpMeasureRestrictionL_pairing hD hsub w _ hφ
    _ = ∫ x, (F : M → ℝ) x * f.val x ∂(μ.restrict D) := by
      have he := hDist (widenSurfaceTest hsub f)
      have hT := transposeEnd_widen_val c hc hcover κ hκ hImm hsub h₁ h₂ a b d ha hb hd f
      change (∫ x, (w : M → ℝ) x * (h ^ 2 * (_ : M → ℝ) x) ∂(μ.restrict D)) = _ at he
      rw [hT] at he
      exact he
    _ = _ := (lpMeasureRestrictionL_pairing hD hsub F f.val hf).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_distributionalIdentity_restrict
