import SecondLemma7TransferResidual
import HolomorphicTraceSecondSegment
import RemainderSmallJacobian

/-!
# Lemma 7 for surface 2: the chart readings of a smoothly immersed realization

For a smoothly immersed realization `R`, an atlas chart `c k` of `M` with `x` in its source and a
chart `j` of `R.F` with `R.emb x` in its source, the reading
`q ↦ chart j (R.emb (coordinates⁻¹ q))` is smooth within the closed half-plane at
`coordinates x` and its one-sided derivative there is invertible
(`EnlargedConformalRealization.embReading_props`).
-/
open Set Filter Function
open scoped Manifold ContDiff Topology
set_option linter.unusedSectionVars false
namespace PLaplaceGenus
universe u
variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
namespace EnlargedConformalRealization
variable {c : ι → RelativelyCompactSurfaceChart M} {hA : OrientedSurfaceCover c}
  {Nd : InteriorConformalDensity c} (R : EnlargedConformalRealization hA Nd)

theorem contDiffWithinAt_chartReading_aux {Φ : M → ℂ} (k : ι)
    (hc : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ (c k).chart.source)
    (hΦ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Φ x) :
    ContDiffWithinAt ℝ ∞ (Φ ∘ (c k).coordinates.symm) (range (𝓡∂ 2)) ((c k).coordinates x) := by
  have hma := IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := ∞) hc
  have h1 := (contMDiffAt_iff_of_mem_maximalAtlas hma
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) (Φ x)) hx (mem_chart_source ℂ (Φ x))).1 hΦ
  simpa using h1.2


theorem isInvertible_chartReading_aux {Φ : M → ℂ} (k : ι)
    (hc : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ (c k).chart.source)
    (hΦ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Φ x) (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ)
    (hAd : HasFDerivWithinAt (Φ ∘ (extChartAt (𝓡∂ 2) x).symm) (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) x x)) :
    (fderivWithin ℝ (Φ ∘ (c k).coordinates.symm) (range (𝓡∂ 2))
      ((c k).coordinates x)).IsInvertible := by
  have hma := IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := 1) hc
  set z := (c k).coordinates x with hzdef
  have hz : z ∈ ((c k).chart.extend (𝓡∂ 2)).target :=
    ((c k).chart.extend (𝓡∂ 2)).map_source (by simpa using hx)
  have hsx : (c k).coordinates.symm z = x := (c k).chart.extend_left_inv hx
  have hdsymm : MDifferentiableWithinAt 𝓘(ℝ, ChartPlane) (𝓡∂ 2) (c k).coordinates.symm
      (range (𝓡∂ 2)) z := mdifferentiableWithinAt_extend_symm hma hz
  have hΦx : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x := hΦ.mdifferentiableAt (by simp)
  have hΦd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ ((c k).coordinates.symm z) := by
    rw [hsx]; exact hΦx
  have U : UniqueMDiffWithinAt 𝓘(ℝ, ChartPlane) (range (𝓡∂ 2)) z :=
    (𝓡∂ 2).uniqueMDiffOn _ ((c k).chart.extend_target_subset_range hz)
  have h1 := mfderiv_comp_mfderivWithin z hΦd hdsymm U
  have hW : fderivWithin ℝ (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) x Φ) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) x x) = (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
    have e : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) x Φ = Φ ∘ (extChartAt (𝓡∂ 2) x).symm := by
      simp [writtenInExtChartAt]
    rw [e]
    exact hAd.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (extChartAt_target_subset_range x
      (mem_extChartAt_target x)))
  have hΦi : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ ((c k).coordinates.symm z)).IsInvertible := by
    rw [hsx, hΦx.mfderiv, hW]
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (ContinuousLinearMap.isInvertible_equiv.comp ContinuousLinearMap.isInvertible_equiv)
  have hR := hΦi.comp (isInvertible_mfderivWithin_extend_symm hma hz)
  rw [← h1, mfderivWithin_eq_fderivWithin] at hR
  exact hR


theorem embReading_props (hE : R.IsSmoothImmersion) (k : ι)
    (hc : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ (c k).chart.source)
    {j : R.κ} (hj : R.emb x ∈ (R.F.chart j).source) :
    ContDiffWithinAt ℝ ∞ (fun q => R.F.chart j (R.emb ((c k).coordinates.symm q)))
        (range (𝓡∂ 2)) ((c k).coordinates x) ∧
      (fderivWithin ℝ (fun q => R.F.chart j (R.emb ((c k).coordinates.symm q)))
        (range (𝓡∂ 2)) ((c k).coordinates x)).IsInvertible := by
  obtain ⟨j', hj', hsm, A, hAd⟩ := hE x
  set g' := (R.F.chart j' ∘ R.emb) ∘ (c k).coordinates.symm with hg'def
  have hg' : ContDiffWithinAt ℝ ∞ g' (range (𝓡∂ 2)) ((c k).coordinates x) :=
    contDiffWithinAt_chartReading_aux k hc hx hsm
  have hg'i := isInvertible_chartReading_aux k hc hx hsm A hAd
  have hsx : (c k).coordinates.symm ((c k).coordinates x) = x := (c k).chart.extend_left_inv hx
  set w := R.F.chart j' (R.emb x) with hwdef
  have hg'w : g' ((c k).coordinates x) = w := by simp only [hg'def, Function.comp_apply, hsx, w]
  have hw : w ∈ R.F.overlap j' j := ⟨(R.F.chart j').map_source hj', by
    show (R.F.chart j').symm w ∈ (R.F.chart j).source
    rw [hwdef, (R.F.chart j').left_inv hj']; exact hj⟩
  set T := R.F.transition j' j
  have hTd : DifferentiableAt ℂ T w := R.F.differentiableAt_transition hw
  have hT : ContDiffAt ℝ ∞ T w := by
    have hd := R.F.differentiableOn_transition j' j
    exact ((hd.contDiffOn (R.F.isOpen_overlap j' j)).contDiffAt
      ((R.F.isOpen_overlap j' j).mem_nhds hw)).restrict_scalars ℝ
  have hd0 : deriv T w ≠ 0 := R.F.deriv_transition_ne_zero hw
  set d := deriv T w
  have hTf : HasFDerivAt T ((mulEquivReal d hd0 : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) w := by
    have h := hTd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    convert h using 1
    ext z
    simp [d, mul_comm]
  have hcont : ContinuousAt (fun q => R.emb ((c k).coordinates.symm q)) ((c k).coordinates x) := by
    have h1 := (c k).chart.continuousAt_extend_symm (I := 𝓡∂ 2) hx
    have h2 : ContinuousAt R.emb ((c k).coordinates.symm ((c k).coordinates x)) := by
      rw [hsx]; exact R.isEmbedding.continuous.continuousAt
    exact h2.comp h1
  have hev : (fun q => R.F.chart j (R.emb ((c k).coordinates.symm q))) =ᶠ[𝓝 ((c k).coordinates x)]
      T ∘ g' := by
    have hsrc : (R.F.chart j).source ∩ (R.F.chart j').source ∈
        𝓝 (R.emb ((c k).coordinates.symm ((c k).coordinates x))) := by
      rw [hsx]
      exact inter_mem ((R.F.chart j).open_source.mem_nhds hj)
        ((R.F.chart j').open_source.mem_nhds hj')
    filter_upwards [hcont.preimage_mem_nhds hsrc] with q hq
    obtain ⟨-, hq'⟩ := hq
    simp only [hg'def, Function.comp_apply, T, HolChartFamily.transition,
      (R.F.chart j').left_inv hq']
  have hval : (fun q => R.F.chart j (R.emb ((c k).coordinates.symm q))) ((c k).coordinates x) =
      (T ∘ g') ((c k).coordinates x) := hev.eq_of_nhds
  constructor
  · have hT' : ContDiffAt ℝ ∞ T (g' ((c k).coordinates x)) := by rw [hg'w]; exact hT
    exact (hT'.comp_contDiffWithinAt _ hg').congr_of_eventuallyEq (nhdsWithin_le_nhds hev) hval
  · have hD' : HasFDerivWithinAt g' (fderivWithin ℝ g' (range (𝓡∂ 2)) ((c k).coordinates x))
        (range (𝓡∂ 2)) ((c k).coordinates x) :=
      (hg'.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hTf' : HasFDerivAt T ((mulEquivReal d hd0 : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
        (g' ((c k).coordinates x)) := by rw [hg'w]; exact hTf
    have hcomp := (hTf'.comp_hasFDerivWithinAt _ hD').congr_of_eventuallyEq
      (nhdsWithin_le_nhds hev) hval
    have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) ((c k).coordinates x) :=
      (𝓡∂ 2).uniqueDiffOn _ ((c k).chart.extend_target_subset_range
        (((c k).chart.extend (𝓡∂ 2)).map_source (by simpa using hx)))
    rw [hcomp.fderivWithin hU]
    exact ContinuousLinearMap.isInvertible_equiv.comp hg'i

end EnlargedConformalRealization
end PLaplaceGenus

#print axioms PLaplaceGenus.EnlargedConformalRealization.contDiffWithinAt_chartReading_aux
#print axioms PLaplaceGenus.EnlargedConformalRealization.isInvertible_chartReading_aux
#print axioms PLaplaceGenus.EnlargedConformalRealization.embReading_props
