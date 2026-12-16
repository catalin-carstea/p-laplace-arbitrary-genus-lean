import SurfaceBoundaryTransitionBounds
import BoundaryAECover

open Set Metric Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNReal ENNReal

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
  {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem exists_boundaryOverlapLocalMap
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {s : Set ℝ} (hs : IsOpen s) (hsub : s ⊆ surfaceBoundaryOverlap e d)
    {y : ℝ} (hy : y ∈ s) :
    ∃ r > 0, closedBall y r ⊆ s ∧
      ∃ D : (Lp ℝ p volume × Lp ℝ p volume) →L[ℝ]
              Lp ℝ p (volume.restrict (closedBall y r)),
        ∀ f, D f = 0 ↔ (f.1 : ℝ → ℝ) =ᵐ[volume.restrict (closedBall y r)]
          (f.2 : ℝ → ℝ) ∘ surfaceBoundaryTransition e d := by
  obtain ⟨r₀, R, L, K, hr₀, hR, hs₀, ht, hm₀, hL, hK⟩ :=
    exists_lipschitz_surfaceBoundaryTransition he hd (hsub hy)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hs.mem_nhds hy)
  let r := min r₀ (δ / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hδ)
  have hsmall : closedBall y r ⊆ closedBall y r₀ :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hrs : closedBall y r ⊆ s :=
    (closedBall_subset_ball ((min_le_right r₀ (δ / 2)).trans_lt
      (half_lt_self hδ))).trans hball
  let g := surfaceBoundaryTransition e d
  let t := closedBall (g y) R
  let μ := volume.restrict (closedBall y r)
  let ν := volume.restrict t
  have hg : ContinuousOn g (closedBall y r) :=
    (contDiffOn_surfaceBoundaryTransition he hd).continuousOn.mono (hsmall.trans hs₀)
  have hm : MapsTo g (closedBall y r) t := hm₀.mono_left hsmall
  have hi : LeftInvOn (surfaceBoundaryTransition d e) g (closedBall y r) :=
    (leftInvOn_surfaceBoundaryTransition he hd).mono (hsmall.trans hs₀)
  obtain ⟨P, hP⟩ := exists_boundaryPullbackL_restrict (p := p)
    isClosed_closedBall.measurableSet hg hm hi hK
  have hμ : μ ≤ (1 : ℝ≥0∞) • volume := by simpa [μ] using Measure.restrict_le_self
  have hν : ν ≤ (1 : ℝ≥0∞) • volume := by simpa [ν] using Measure.restrict_le_self
  let A : Lp ℝ p volume →L[ℝ] Lp ℝ p μ :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  let B : Lp ℝ p volume →L[ℝ] Lp ℝ p ν :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν
  let D : (Lp ℝ p volume × Lp ℝ p volume) →L[ℝ] Lp ℝ p μ :=
    A.comp (ContinuousLinearMap.fst ℝ _ _) -
      P.comp (B.comp (ContinuousLinearMap.snd ℝ _ _))
  refine ⟨r, hr, hrs, D, fun f => ?_⟩
  have ha : (A f.1 : ℝ → ℝ) =ᵐ[μ] f.1 :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ f.1
  have hb : (B f.2 : ℝ → ℝ) =ᵐ[ν] f.2 :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν f.2
  have hc : (P (B f.2) : ℝ → ℝ) =ᵐ[μ] (f.2 : ℝ → ℝ) ∘ g :=
    (hP (B f.2)).trans
      (ae_eq_boundaryPullback_restrict isClosed_closedBall.measurableSet hg hm hi hK hb)
  change A f.1 - P (B f.2) = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    exact ha.symm.trans ((h ▸ hc))
  · intro h
    exact Lp.ext (ha.trans (h.trans hc.symm))

/-- Compatibility of two global boundary Lp classes on an open chart overlap
defines a closed linear subspace of their product. -/
theorem exists_closed_boundaryOverlapSubmodule
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
    {s : Set ℝ} (hs : IsOpen s) (hsub : s ⊆ surfaceBoundaryOverlap e d) :
    ∃ K : Submodule ℝ (Lp ℝ p volume × Lp ℝ p volume), IsClosed K.carrier ∧
      ∀ f, f ∈ K ↔ (f.1 : ℝ → ℝ) =ᵐ[volume.restrict s]
        (f.2 : ℝ → ℝ) ∘ surfaceBoundaryTransition e d := by
  classical
  choose r hr hrs D hD using fun y : s =>
    exists_boundaryOverlapLocalMap (p := p) he hd hs hsub y.property
  let K : Submodule ℝ (Lp ℝ p volume × Lp ℝ p volume) :=
    ⨅ y : s, (D y).ker
  refine ⟨K, ?_, fun f => ?_⟩
  · change IsClosed (⨅ y : s, (D y).ker : Submodule ℝ _).carrier
    have hcarrier : K.carrier = ⋂ y : s, ((D y).ker).carrier := by
      ext f
      change f ∈ K ↔ _
      rw [Set.mem_iInter]
      exact Submodule.mem_iInf _
    change IsClosed K.carrier
    rw [hcarrier]
    exact isClosed_iInter fun y => (D y).isClosed_ker
  · change f ∈ (⨅ y : s, (D y).ker) ↔ _
    rw [Submodule.mem_iInf]
    constructor
    · intro h
      exact ae_eq_restrict_of_locally_closedBall fun y hy =>
        ⟨r ⟨y, hy⟩, hr ⟨y, hy⟩, (hD ⟨y, hy⟩ f).1 (h ⟨y, hy⟩)⟩
    · intro h y
      exact (hD y f).2 (h.filter_mono (ae_mono (Measure.restrict_mono_set _ (hrs y))))

end PLaplaceGenus
