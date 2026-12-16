import SurfaceChartMetricIsometry
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity
import IntrinsicSurfaceMetric

open scoped Manifold ContDiff

namespace PLaplaceGenus

section Saturation

variable {M : Type*} [TopologicalSpace M]
  [c : ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Enlarge the chosen atlas to the maximal smooth atlas while retaining the preferred charts. -/
noncomputable abbrev surfaceMaximalChartedSpace : ChartedSpace (EuclideanHalfSpace 2) M where
  atlas := IsManifold.maximalAtlas (𝓡∂ 2) ∞ M
  chartAt := chartAt (EuclideanHalfSpace 2)
  mem_chart_source := mem_chart_source (EuclideanHalfSpace 2)
  chart_mem_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞)

/-- The maximal smooth atlas is compatible with the surface model. -/
theorem surfaceMaximalIsManifold :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 2) ∞ M _ (surfaceMaximalChartedSpace (M := M))  := by
  refine @IsManifold.mk ℝ _ _ _ _ _ _ (𝓡∂ 2) ∞ M _ (surfaceMaximalChartedSpace (M := M)) ?_
  refine @HasGroupoid.mk _ _ M _ (surfaceMaximalChartedSpace (M := M)) _ ?_
  intro e e' he he'
  exact @IsManifold.compatible_of_mem_maximalAtlas ℝ _ _ _ _ _ _ (𝓡∂ 2) ∞ M _ c e e' he he'

end Saturation

section Checks

variable {M N : Type*} [tm : TopologicalSpace M] [tn : TopologicalSpace N]
  [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]
  [cn : ChartedSpace (EuclideanHalfSpace 2) N] [inn : IsManifold (𝓡∂ 2) ∞ N]

local notation "cm'" => @surfaceMaximalChartedSpace M tm cm im
local notation "cn'" => @surfaceMaximalChartedSpace N tn cn inn
local notation "im'" => @surfaceMaximalIsManifold M tm cm im

theorem contMDiff_surfaceMaximal_iff {f : M → N} :
    @ContMDiff ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm _ _ _ _ _ (𝓡∂ 2) N tn cn ∞ f ↔
    @ContMDiff ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm' _ _ _ _ _ (𝓡∂ 2) N tn cn' ∞ f :=
  by
    unfold ContMDiff
    apply forall_congr'
    intro x
    simp only [contMDiffAt_iff]
    rfl

theorem mfderiv_surfaceMaximal (f : M → N) (x : M) :
    @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm _ _ _ _ _ (𝓡∂ 2) N tn cn f x =
    @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm' _ _ _ _ _ (𝓡∂ 2) N tn cn' f x := by
      unfold mfderiv
      have h : @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm _ _ _ _ _ (𝓡∂ 2) N tn cn f x =
          @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm' _ _ _ _ _ (𝓡∂ 2) N tn cn' f x := by
        simp only [MDifferentiableAt, ChartedSpace.liftPropAt_iff]
        rfl
      with_unfolding_all rw [h]
      with_unfolding_all rfl

/-- View a smooth diffeomorphism over both enlarged atlases. -/
def _root_.Diffeomorph.surfaceMaximal
    (f : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡∂ 2) (𝓡∂ 2) M tm cm N tn cn ∞) :
    @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡∂ 2) (𝓡∂ 2) M tm cm' N tn cn' ∞ := by
  let e := f.toEquiv
  have hf := (@contMDiff_surfaceMaximal_iff M N tm tn cm im cn inn _).mp f.contMDiff
  have hi := (@contMDiff_surfaceMaximal_iff N M tn tm cn inn cm im _).mp f.symm.contMDiff
  letI : ChartedSpace (EuclideanHalfSpace 2) M := cm'
  letI : ChartedSpace (EuclideanHalfSpace 2) N := cn'
  exact ({ toEquiv := e, contMDiff_toFun := hf, contMDiff_invFun := hi } :
    M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ N)

@[simp] theorem _root_.Diffeomorph.surfaceMaximal_toHomeomorph
    (f : M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ N) :
    @Diffeomorph.toHomeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡∂ 2) (𝓡∂ 2) M tm cm' N tn cn' ∞
      (f.surfaceMaximal) = f.toHomeomorph := by
  ext x
  rfl

end Checks

open Bundle in
/-- Use an intrinsic metric with the enlarged atlas. The fibrewise inner products are retained. -/
noncomputable def IntrinsicMetric.surfaceMaximal {M : Type*} [tm : TopologicalSpace M]
    [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]
    (g : IntrinsicMetric M) :
    @IntrinsicMetric M tm (@surfaceMaximalChartedSpace M tm cm im)
      (@surfaceMaximalIsManifold M tm cm im) := by
  let gi := g.inner
  have gs := g.symm
  have gp := g.pos
  have gb := g.isVonNBounded
  have gh (x : M) := (FiberBundle.continuousAt_totalSpace _ _).mp
    (g.continuous.continuousAt (x := x))
  letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
  letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
  refine ({ inner := gi, symm := gs, pos := gp, isVonNBounded := gb,
            continuous := ?_ } : IntrinsicMetric M)
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  with_unfolding_all exact gh x

section
variable {M : Type*} [tm : TopologicalSpace M]
    [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]
local notation "cm'" => @surfaceMaximalChartedSpace M tm cm im
local notation "im'" => @surfaceMaximalIsManifold M tm cm im

theorem intrinsicChartPlaneMetric_surfaceMaximal
    (g : IntrinsicMetric M) (c : RelativelyCompactSurfaceChart M) :
    @intrinsicChartPlaneMetric M tm cm' im' (IntrinsicMetric.surfaceMaximal g) c =
      intrinsicChartPlaneMetric g c := by
  funext x i j
  unfold intrinsicChartPlaneMetric intrinsicChartMetric intrinsicInverseChartDeriv
  have e (f : EuclideanHalfSpace 2 → M) (y : EuclideanHalfSpace 2) :
      @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _ _ _ _ _ _ (𝓡∂ 2) M tm cm f y =
      @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _ _ _ _ _ _ (𝓡∂ 2) M tm cm' f y := by
    unfold mfderiv
    have h : @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _
        _ _ _ _ _ (𝓡∂ 2) M tm cm f y =
        @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _
        _ _ _ _ _ (𝓡∂ 2) M tm cm' f y := by
      simp only [MDifferentiableAt, ChartedSpace.liftPropAt_iff]
      rfl
    with_unfolding_all rw [h]
    with_unfolding_all rfl
  with_unfolding_all rw [← e]
  with_unfolding_all rfl
end
section
variable {M N : Type*} [tm : TopologicalSpace M] [tn : TopologicalSpace N]
    [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]
    [cn : ChartedSpace (EuclideanHalfSpace 2) N] [inn : IsManifold (𝓡∂ 2) ∞ N]
local notation "cm'" => @surfaceMaximalChartedSpace M tm cm im
local notation "cn'" => @surfaceMaximalChartedSpace N tn cn inn
local notation "im'" => @surfaceMaximalIsManifold M tm cm im
local notation "in'" => @surfaceMaximalIsManifold N tn cn inn

/-- Preservation of the intrinsic metric is invariant under enlarging the atlases. -/
theorem PreservesIntrinsicMetric.surfaceMaximal {e : M ≃ₜ N}
    {gM : IntrinsicMetric M} {gN : IntrinsicMetric N}
    (h : PreservesIntrinsicMetric e gM gN) :
    @PreservesIntrinsicMetric M N tm tn cm' cn' im' in' e
      (IntrinsicMetric.surfaceMaximal gM) (IntrinsicMetric.surfaceMaximal gN) := by
  intro p v w
  with_unfolding_all rw [← @mfderiv_surfaceMaximal M N tm tn cm im cn inn e p]
  with_unfolding_all exact h p v w

end
end PLaplaceGenus

namespace SmoothPartitionOfUnity
open PLaplaceGenus

variable {ι M : Type*} [tm : TopologicalSpace M]
    [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]
local notation "cm'" => @surfaceMaximalChartedSpace M tm cm im

/-- Regard a smooth partition of unity as a partition in the enlarged atlas. -/
def surfaceMaximal {s : Set M} (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M s) :
    @SmoothPartitionOfUnity ι _ _ _ _ _ (𝓡∂ 2) M tm cm' s := by
  let f : ι → M → ℝ := fun i => ρ i
  have h (i : ι) (x : M) := contMDiffAt_iff.mp ((ρ i).contMDiff x)
  have hl := ρ.locallyFinite
  have hn := ρ.nonneg
  have hOne (x : M) (hx : x ∈ s) := ρ.sum_eq_one hx
  have hLe := ρ.sum_le_one
  letI : ChartedSpace (EuclideanHalfSpace 2) M := cm'
  refine ({ toFun := fun i => ⟨f i, ?_⟩
            locallyFinite' := hl
            nonneg' := hn
            sum_eq_one' := hOne
            sum_le_one' := hLe } : SmoothPartitionOfUnity ι (𝓡∂ 2) M s)
  unfold ContMDiff
  intro x
  apply contMDiffAt_iff.mpr
  exact h i x

@[simp] theorem surfaceMaximal_apply {s : Set M}
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M s) (i : ι) (x : M) :
    ρ.surfaceMaximal i x = ρ i x := rfl

theorem surfaceMaximal_isSubordinate {s : Set M}
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M s) {U : ι → Set M} (h : ρ.IsSubordinate U) :
    @SmoothPartitionOfUnity.IsSubordinate ι _ _ _ _ _ (𝓡∂ 2) M tm cm' s
      (ρ.surfaceMaximal) U := h

end SmoothPartitionOfUnity
