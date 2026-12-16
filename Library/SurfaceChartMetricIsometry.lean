import IntrinsicSurfaceMetric

open Set Bundle Matrix
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N]

/-- The tangent pairing of the target metric agrees with the source pairing after applying
the derivative of the homeomorphism. -/
def PreservesIntrinsicMetric (e : M ≃ₜ N)
    (gM : IntrinsicMetric M) (gN : IntrinsicMetric N) : Prop :=
  ∀ (p : M) (v w : TangentSpace (𝓡∂ 2) p),
    gN.inner (e p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p w) =
      gM.inner p v w

theorem intrinsicChartMetric_eq_of_isometry (e : M ≃ₜ N)
    (he : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) e)
    (he_inv : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) e.symm)
    (gM : IntrinsicMetric M) (gN : IntrinsicMetric N) (hiso : PreservesIntrinsicMetric e gM gN)
    (c : RelativelyCompactSurfaceChart N) (d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ N)
    (hinv : (d.chart.symm : EuclideanHalfSpace 2 → M) = e.symm ∘ c.chart.symm) :
    EqOn (intrinsicChartMetric gM d) (intrinsicChartMetric gN c) c.chart.target := by
  intro x hx
  have hc_within := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) hc x hx
  have hc_diff := (hc_within.contMDiffAt (c.chart.open_target.mem_nhds hx)).mdifferentiableAt
    (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hd_diff : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) d.chart.symm x := by
    rw [hinv]
    exact (he_inv _).comp x hc_diff
  have heq : e ∘ d.chart.symm = (c.chart.symm : EuclideanHalfSpace 2 → N) := by
    rw [hinv]
    funext y
    exact e.apply_symm_apply _
  have hpt : e (d.chart.symm x) = c.chart.symm x :=
    congrFun heq x
  have hderiv :
      intrinsicInverseChartDeriv c x =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) e (d.chart.symm x)) ∘L intrinsicInverseChartDeriv d x := by
    unfold intrinsicInverseChartDeriv
    rw [← heq]
    exact mfderiv_comp x (he _) hd_diff
  ext i j
  simp only [intrinsicChartMetric, hderiv]
  rw [← hpt]
  exact (hiso _ _ _).symm

theorem intrinsicChartPlaneMetric_eq_of_isometry [T2Space N] (e : M ≃ₜ N)
    (he : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) e)
    (he_inv : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) e.symm)
    (gM : IntrinsicMetric M) (gN : IntrinsicMetric N) (hiso : PreservesIntrinsicMetric e gM gN)
    (c : RelativelyCompactSurfaceChart N) (d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ N)
    (hinv : (d.chart.symm : EuclideanHalfSpace 2 → M) = e.symm ∘ c.chart.symm) :
    EqOn (intrinsicChartPlaneMetric gM d) (intrinsicChartPlaneMetric gN c) c.coordinateClosure := by
  rintro _ ⟨x, hx, rfl⟩
  have hs : x ∈ c.coordinates.source := by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
      using c.compact_closure_source.2 hx
  have ht := c.coordinates.map_source hs
  exact intrinsicChartMetric_eq_of_isometry e he he_inv gM gN hiso c d hc hinv
    (((c.chart.extend_target (I := 𝓡∂ 2)) ▸ ht).1)

theorem intrinsicChartPlaneMetric_eqOn_domain_of_isometry [T2Space N] (e : M ≃ₜ N)
    (he : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) e)
    (he_inv : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) e.symm)
    (gM : IntrinsicMetric M) (gN : IntrinsicMetric N) (hiso : PreservesIntrinsicMetric e gM gN)
    (c : RelativelyCompactSurfaceChart N) (d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) N)
    (hinv : (d.chart.symm : EuclideanHalfSpace 2 → M) = e.symm ∘ c.chart.symm) :
    EqOn (intrinsicChartPlaneMetric gM d) (intrinsicChartPlaneMetric gN c) c.domain :=
  (intrinsicChartPlaneMetric_eq_of_isometry e he he_inv gM gN hiso c d
    (IsManifold.subset_maximalAtlas hc) hinv).mono (c.domain_subset_coordinateClosure hc)

end PLaplaceGenus
