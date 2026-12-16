import SurfaceChartMetricIsometry
import SurfaceChartPullback

noncomputable section

open Set Bundle Matrix
open scoped Manifold ContDiff

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace H N] [IsManifold HS ∞ M] [IsManifold HS ∞ N]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Agreement of intrinsic metric matrices on an atlas and its transported
copy is pointwise agreement of the original metrics under the map. -/
theorem preservesIntrinsicMetric_of_transportedChartMetrics
    (e : M ≃ₘ^∞⟮HS, HS⟯ N)
    (c : ι → RelativelyCompactSurfaceChart N)
    (hd : ∀ i, ((c i).pullbackChart e.toHomeomorph).chart ∈ atlas H M)
    (hcover : (⋃ i, (c i).source) = univ)
    (gM : IntrinsicMetric M) (gN : IntrinsicMetric N)
    (hG : ∀ i, EqOn (intrinsicChartPlaneMetric gM ((c i).pullbackChart e.toHomeomorph))
      (intrinsicChartPlaneMetric gN (c i)) (c i).coordinateClosure) :
    PreservesIntrinsicMetric e.toHomeomorph gM gN := by
  intro x v w
  have hmem : e x ∈ ⋃ i, (c i).source := by rw [hcover]; exact mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  let d := (c i).pullbackChart e.toHomeomorph
  let y := (c i).chart (e x)
  let P := intrinsicInverseChartDeriv d y
  let Q := intrinsicInverseChartDeriv (c i) y
  have hxc := (c i).source_subset hi
  have hy : y ∈ (c i).chart.target := (c i).chart.map_source hxc
  have hy' : y ∈ d.chart.target := by simpa only [d, pullbackChart_chart_target] using hy
  have hq : (HS) y ∈ (c i).coordinateClosure :=
    ⟨e x, subset_closure hi, rfl⟩
  have hback : (c i).chart.symm y = e x := (c i).chart.left_inv hxc
  have hback' : d.chart.symm y = x := by
    change e.symm ((c i).chart.symm y) = x
    rw [hback, e.symm_apply_apply]
  have hEq : (e ∘ d.chart.symm : H → N) = (c i).chart.symm := by
    funext z
    exact e.apply_symm_apply _
  have hQ : Q = (mfderiv HS HS e (d.chart.symm y)).comp P := by
    unfold Q P intrinsicInverseChartDeriv
    rw [← hEq]
    exact mfderiv_comp y (e.mdifferentiable (by simp) _) <|
      (mdifferentiable_of_mem_atlas (I := HS) (hd i)).symm.mdifferentiableAt hy'
  have hP : Function.Surjective P :=
    (mdifferentiable_of_mem_atlas (I := HS) (hd i)).symm.mfderiv_surjective hy'
  let B₀ := (gM.inner (d.chart.symm y)).bilinearComp P P
  let B₁ := (gN.inner ((c i).chart.symm y)).bilinearComp Q Q
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hBlin : B₀.toLinearMap = B₁.toLinearMap := by
    apply b.toBasis.ext
    intro j
    have hlin : (B₀ (b j)).toLinearMap = (B₁ (b j)).toLinearMap := by
      apply b.toBasis.ext
      intro k
      have h := hG i hq
      unfold intrinsicChartPlaneMetric at h
      rw [(HS).left_inv] at h
      exact congrFun (congrFun h j) k
    change B₀ (b j) = B₁ (b j)
    apply ContinuousLinearMap.ext
    intro t
    exact DFunLike.congr_fun hlin t
  have hB : B₀ = B₁ := by
    apply ContinuousLinearMap.ext
    intro s
    exact DFunLike.congr_fun hBlin s
  have hpoint (s t : SurfacePlane) :
      gN.inner ((c i).chart.symm y) (Q s) (Q t) = gM.inner (d.chart.symm y) (P s) (P t) :=
    DFunLike.congr_fun (DFunLike.congr_fun hB.symm s) t
  obtain ⟨s, hs⟩ := hP v
  obtain ⟨t, ht⟩ := hP w
  have hp := hpoint s t
  rw [hQ] at hp
  change gN.inner ((c i).chart.symm y)
    (mfderiv HS HS e (d.chart.symm y) (P s)) (mfderiv HS HS e (d.chart.symm y) (P t)) =
      gM.inner (d.chart.symm y) (P s) (P t) at hp
  rw [hs, ht] at hp
  erw [hback, hback'] at hp
  exact hp

end PLaplaceGenus

#print axioms PLaplaceGenus.preservesIntrinsicMetric_of_transportedChartMetrics
