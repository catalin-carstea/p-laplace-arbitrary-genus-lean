import SurfaceDevelopingChartWriteH2
import WolffGraphPartitionExtension
import WolffLpRestriction

noncomputable section

set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι α : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [Fintype α]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "ν" D => (Measure.restrict (surfaceDevelopingAreaMeasure c κ ρ) D)

include hc horient hκ hImm hρ in
/-- Assemble the localized chart extensions of a partition into a single
forcing extension. Its physical restriction is the original (L^2)
section and the same map serves every semiclassical scale. -/
theorem surfaceDeveloping_exists_forcingExtension_of_chart_patches
    {D₁ D : Set M} (hD : D₁ ⊆ D)
    (Ω U : ι → Opens E) (hU : ∀ i, (U i : Set E) ⊆ (c i).domain)
    (hUD : ∀ i, (c i).coordinates.symm '' (U i : Set E) ⊆ D)
    (J : ∀ i, Lp ℝ 2 (ν D₁) →L[ℝ] ChartValue (Ω i))
    (J' : ∀ i, Lp ℝ 2 (ν D) →L[ℝ] ChartValue (U i))
    (hJ' : ∀ i u, (J' i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)]
      (u : M → ℝ) ∘ (c i).coordinates.symm)
    (j : α → ι) (B : α → Opens E)
    (hB : ∀ p, (B p : Set E) ⊆ (c (j p)).domain)
    (hBD : ∀ p, (c (j p)).coordinates.symm '' (B p : Set E) ⊆ D)
    (P : ∀ p, ChartSobolevGraph Ω 2 J →L[ℝ] AffineSobolevSpace (B p) 2)
    (K₀ : α → Set E)
    (hP : ∀ p f, ∀ᵐ x ∂((volume : Measure E).restrict (B p)),
      x ∉ K₀ p → Wkp.value 2 (P p f) x = 0)
    (C₀ : α → ℝ) (hC₀ : ∀ p, 0 ≤ C₀ p)
    (hPnorm : ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ p f,
      semiclassicalWkpNormSq h 2 (P p f) ≤ C₀ p * chartSobolevGraphNormSq h f)
    (V : α → ι → Opens E) (hVU : ∀ p i, V p i ≤ U i)
    (Φ : α → ι → E → E) (G : ∀ p i, H2ChartMap (V p i) (B p) (Φ p i))
    (hOverlap : ∀ p i q, q ∈ U i →
      (q ∈ V p i ↔ (c i).coordinates.symm q ∈ (c (j p)).coordinates.symm '' (B p : Set E)))
    (hΦ : ∀ p i q, q ∈ V p i → Φ p i q = (c (j p)).coordinates ((c i).coordinates.symm q))
    (K : α → ι → Set E) (hK : ∀ p i, IsClosed (K p i))
    (hKV : ∀ p i, (U i : Set E) ∩ K p i ⊆ V p i)
    (hSupportOverlap : ∀ p i q, q ∈ V p i → q ∉ K p i → Φ p i q ∉ K₀ p)
    (hPartition : ∀ f : ChartSobolevGraph Ω 2 J,
      (fun x => ∑ p, ((c (j p)).coordinates.symm '' (B p : Set E)).indicator
        ((Wkp.value 2 (P p f) : E → ℝ) ∘ (c (j p)).coordinates) x) =ᵐ[ν D₁] f.val.1) :
    ∃ (C : ℝ) (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph U 2 J'),
      0 ≤ C ∧
      (∀ f, lpMeasureRestrictionL
        (Measure.restrict_mono_set (surfaceDevelopingAreaMeasure c κ ρ) hD) (Ext f).val.1 = f.val.1) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ f,
        Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤ C * Real.sqrt (chartSobolevGraphNormSq h f) := by
  classical
  have hν : (ν D₁) ≤ (ν D) := Measure.restrict_mono_set _ hD
  let pull := lpMeasureRestrictionL hν
  choose C L hC hLvalue hLnorm using fun p =>
    surfaceDeveloping_exists_chartWriteH2Graph c hc horient κ hκ hImm ρ hρ (j p) (B p)
      (hB p) (hBD p) U hU hUD J' hJ' (V p) (hVU p) (Φ p) (G p)
      (hOverlap p) (hΦ p) (K₀ p) (K p) (hK p) (hKV p) (hSupportOverlap p) (P p) (hP p)
  have hPart (f : ChartSobolevGraph Ω 2 J) : ∑ p, pull (L p f).val.1 = f.val.1 := by
    apply Lp.ext
    have hread (p : α) : (pull (L p f).val.1 : M → ℝ) =ᵐ[ν D₁]
        ((c (j p)).coordinates.symm '' (B p : Set E)).indicator
          ((Wkp.value 2 (P p f) : E → ℝ) ∘ (c (j p)).coordinates) :=
      (lpMeasureRestrictionL_apply_ae hν (L p f).val.1).trans
        ((hLvalue p f).filter_mono (ae_mono hν))
    have hreadAll := Filter.eventually_all.2 hread
    refine (Lp.coeFn_finsetSum Finset.univ (fun p => pull (L p f).val.1)).trans ?_
    filter_upwards [hreadAll, hPartition f] with x hx hxPart
    simp only [Finset.sum_apply, hx]
    exact hxPart
  let Csum := ∑ p, C p * C₀ p
  have hCsum : 0 ≤ Csum := Finset.sum_nonneg fun p _ => mul_nonneg (hC p) (hC₀ p)
  have hGraphN (h : ℝ) (f : ChartSobolevGraph Ω 2 J) : 0 ≤ chartSobolevGraphNormSq h f :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => semiclassicalWkpNormSq_nonneg h 2 (f.val.2 i))
  have hPatch (h : ℝ) (hh : 0 ≤ h) (h₁ : h ≤ 1) (p : α) (f : ChartSobolevGraph Ω 2 J) :
      chartSobolevGraphNormSq h (L p f) ≤ Csum * chartSobolevGraphNormSq h f := by
    have hle : C p * C₀ p ≤ Csum :=
      Finset.single_le_sum (f := fun a => C a * C₀ a)
        (fun a _ => mul_nonneg (hC a) (hC₀ a)) (Finset.mem_univ _)
    calc
      _ ≤ C p * semiclassicalWkpNormSq h 2 (P p f) := hLnorm p h hh h₁ f
      _ ≤ C p * (C₀ p * chartSobolevGraphNormSq h f) :=
        mul_le_mul_of_nonneg_left (hPnorm h hh h₁ p f) (hC p)
      _ = (C p * C₀ p) * chartSobolevGraphNormSq h f := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (hGraphN h f)
  have hLift := chartSobolevGraph_partitionExtension pull L hPart hPatch
  refine Exists.elim hLift (fun Ext hExt => ?_)
  let C' := (Fintype.card α : ℝ) ^ 2 * Csum
  have hC' : 0 ≤ C' := mul_nonneg (sq_nonneg _) hCsum
  refine ⟨Real.sqrt C', Ext, Real.sqrt_nonneg _, hExt.1, ?_⟩
  intro h hh h₁ f
  calc
    _ ≤ Real.sqrt (C' * chartSobolevGraphNormSq h f) := Real.sqrt_le_sqrt (hExt.2 h hh h₁ f)
    _ = _ := Real.sqrt_mul hC' _

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_exists_forcingExtension_of_chart_patches
