import SurfaceBoundaryCoordinates
import BoundaryCoordinateChange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Metric Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNReal ENNReal

namespace PLaplaceGenus

private theorem lipschitzOnWith_closedBall_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) {a r : ℝ} (hr : 0 ≤ r)
    (hsub : closedBall a r ⊆ s) : ∃ C : ℝ≥0, LipschitzOnWith C f (closedBall a r) := by
  have hd : ContinuousOn (deriv f) s := hf.continuousOn_deriv_of_isOpen hs le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn (hd.mono hsub)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC a (mem_closedBall_self hr))
  refine ⟨⟨C, hC₀⟩, (convex_closedBall a r).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_⟩
  · exact fun x hx => (hf.differentiableOn one_ne_zero x (hsub hx)).differentiableAt
      (hs.mem_nhds (hsub hx))
  · exact fun x hx => NNReal.coe_le_coe.1 (hC x hx)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
  {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}

/-- On sufficiently small closed intervals inside the overlap, the boundary
transition and its inverse have finite Lipschitz constants. -/
theorem exists_lipschitz_surfaceBoundaryTransition
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {y : ℝ} (hy : y ∈ surfaceBoundaryOverlap e d) :
    ∃ (r R : ℝ) (L K : ℝ≥0), 0 < r ∧ 0 < R ∧
      closedBall y r ⊆ surfaceBoundaryOverlap e d ∧
      closedBall (surfaceBoundaryTransition e d y) R ⊆ surfaceBoundaryOverlap d e ∧
      MapsTo (surfaceBoundaryTransition e d) (closedBall y r)
        (closedBall (surfaceBoundaryTransition e d y) R) ∧
      LipschitzOnWith L (surfaceBoundaryTransition e d) (closedBall y r) ∧
      LipschitzOnWith K (surfaceBoundaryTransition d e)
        (closedBall (surfaceBoundaryTransition e d y) R) := by
  let g := surfaceBoundaryTransition e d
  let h := surfaceBoundaryTransition d e
  let s := surfaceBoundaryOverlap e d
  let t := surfaceBoundaryOverlap d e
  have hs : IsOpen s := isOpen_surfaceBoundaryOverlap e d
  have ht : IsOpen t := isOpen_surfaceBoundaryOverlap d e
  have hgt : g y ∈ t := mapsTo_surfaceBoundaryTransition he hd hy
  have hg : ContDiffOn ℝ 1 g s := (contDiffOn_surfaceBoundaryTransition he hd).of_le (by simp)
  have hh : ContDiffOn ℝ 1 h t := (contDiffOn_surfaceBoundaryTransition hd he).of_le (by simp)
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 (ht.mem_nhds hgt)
  have hgc : ContinuousAt g y := (hg.continuousOn y hy).continuousAt (hs.mem_nhds hy)
  have hball : g ⁻¹' ball (g y) (R / 2) ∈ 𝓝 y :=
    hgc (Metric.ball_mem_nhds _ (half_pos hR))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (hs.mem_nhds hy) hball)
  have hrhalf : closedBall y (r / 2) ⊆ s ∩ g ⁻¹' ball (g y) (R / 2) :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrsub
  have hsub₁ : closedBall y (r / 2) ⊆ s := hrhalf.trans inter_subset_left
  have hsub₂ : closedBall (g y) (R / 2) ⊆ t :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRsub
  have hmaps : MapsTo g (closedBall y (r / 2)) (closedBall (g y) (R / 2)) :=
    fun x hx => ball_subset_closedBall (hrhalf hx).2
  obtain ⟨L, hL⟩ := lipschitzOnWith_closedBall_of_contDiffOn hs hg (half_pos hr).le hsub₁
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiffOn ht hh (half_pos hR).le hsub₂
  exact ⟨r / 2, R / 2, L, K, half_pos hr, half_pos hR, hsub₁, hsub₂, hmaps, hL, hK⟩

/-- The fractional seminorm pulls back on actual surface boundary overlaps
with the local bounds supplied by the smooth charts. -/
theorem exists_boundaryDoubleIntegral_surfaceTransition_le
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {y : ℝ} (hy : y ∈ surfaceBoundaryOverlap e d) :
    ∃ (r R : ℝ) (L K : ℝ≥0), 0 < r ∧ 0 < R ∧
      closedBall y r ⊆ surfaceBoundaryOverlap e d ∧
      closedBall (surfaceBoundaryTransition e d y) R ⊆ surfaceBoundaryOverlap d e ∧
      ∀ {p : ℝ} (_ : 0 ≤ p) {f : ℝ → ℝ}, Measurable f →
        boundaryDoubleIntegral (volume.restrict (closedBall y r)) p
            (f ∘ surfaceBoundaryTransition e d) ≤
          (L : ℝ≥0∞) ^ p * ((K : ℝ≥0∞) * K) *
            boundaryDoubleIntegral (volume.restrict (closedBall (surfaceBoundaryTransition e d y) R)) p f := by
  obtain ⟨r, R, L, K, hr, hR, hsub₁, hsub₂, hmaps, hL, hK⟩ :=
    exists_lipschitz_surfaceBoundaryTransition he hd hy
  refine ⟨r, R, L, K, hr, hR, hsub₁, hsub₂, fun {p} hp {f} hf => ?_⟩
  refine boundaryDoubleIntegral_restrict_comp_le hp isClosed_closedBall.measurableSet hf
    ((contDiffOn_surfaceBoundaryTransition he hd).continuousOn.mono hsub₁) hmaps ?_ hL hK
  exact (leftInvOn_surfaceBoundaryTransition he hd).mono hsub₁

/-- On the same local boundary patches, chart pullback is bounded on
ordinary Lp boundary values and agrees with pointwise composition. -/
theorem exists_boundaryLp_surfaceTransition_pullback {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {y : ℝ} (hy : y ∈ surfaceBoundaryOverlap e d) :
    ∃ (r R : ℝ), 0 < r ∧ 0 < R ∧
      closedBall y r ⊆ surfaceBoundaryOverlap e d ∧
      closedBall (surfaceBoundaryTransition e d y) R ⊆ surfaceBoundaryOverlap d e ∧
      ∃ P : Lp ℝ p (volume.restrict (closedBall (surfaceBoundaryTransition e d y) R)) →L[ℝ]
          Lp ℝ p (volume.restrict (closedBall y r)),
        ∀ f, (P f : ℝ → ℝ) =ᵐ[volume.restrict (closedBall y r)]
          f ∘ surfaceBoundaryTransition e d := by
  obtain ⟨r, R, _, K, hr, hR, hsub₁, hsub₂, hmaps, _, hK⟩ :=
    exists_lipschitz_surfaceBoundaryTransition he hd hy
  refine ⟨r, R, hr, hR, hsub₁, hsub₂, ?_⟩
  exact exists_boundaryPullbackL_restrict isClosed_closedBall.measurableSet
    ((contDiffOn_surfaceBoundaryTransition he hd).continuousOn.mono hsub₁) hmaps
    ((leftInvOn_surfaceBoundaryTransition he hd).mono hsub₁) hK

end PLaplaceGenus
