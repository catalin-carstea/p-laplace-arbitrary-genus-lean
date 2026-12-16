import SecondLemma7TransferHarmonic

/-!
# Lemma 7 for surface 2: smooth functions on `M` read smoothly in the charts of `Y` at interior
points

For a smoothly immersed realization `R` and an interior point `x` of `M`, the chart reading of
`R.emb` at `x` is a local diffeomorphism (inverse function theorem). Hence for every smooth
`h : M → ℝ` the chart reading `z ↦ R.extR h ((chart i).symm z)` of its transport is smooth at
`chart i (R.emb x)`, in every chart `i` of `R` whose source contains `R.emb x`.

* `contDiffAt_chartRead_extR` : the smoothness.
* `SecondLemma7HarmonicLaplaceTransfer` (residual) : the vanishing of the Laplacian alone.
* `secondLemma7HarmonicPointTransfer_of_laplace`.
* `secondLemma7ImmersionTransfer_of_laplace`, `secondLemma7ChartPremise_of_laplace`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

namespace EnlargedConformalRealization

variable {c : ι → RelativelyCompactSurfaceChart M} {hA : OrientedSurfaceCover c}
  {N : InteriorConformalDensity c} (R : EnlargedConformalRealization hA N)

/-- **Interior points: transported smooth functions read smoothly in the charts of `Y`.** -/
theorem contDiffAt_chartRead_extR (hE : R.IsSmoothImmersion) {h : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) {x : M} (hx : x ∈ (𝓡∂ 2).interior M) {i : R.κ}
    (hi : R.emb x ∈ (R.F.chart i).source) :
    ContDiffAt ℝ ∞ (fun z => R.extR h ((R.F.chart i).symm z)) (R.F.chart i (R.emb x)) := by
  obtain ⟨j, hj, hsm, A, hAd⟩ := hE x
  set y₀ := extChartAt (𝓡∂ 2) x x with hy₀
  have hrange : range (𝓡∂ 2) ∈ 𝓝 y₀ := range_mem_nhds_isInteriorPoint hx
  set φ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    (R.F.chart j ∘ R.emb) ∘ (extChartAt (𝓡∂ 2) x).symm with hφdef
  -- smoothness and derivative of the chart reading of the embedding
  have hφ : ContDiffAt ℝ ∞ φ y₀ := by
    have h1 := (contMDiffAt_iff.1 hsm).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h1
    exact h1.contDiffAt hrange
  have hφ' : HasFDerivAt φ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) y₀ :=
    hAd.hasFDerivAt hrange
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hφ.hasStrictFDerivAt hφ' hn
  set ψ := hs.localInverse φ A y₀ with hψdef
  have hψ : ContDiffAt ℝ ∞ ψ (φ y₀) := hφ.to_localInverse hφ' hn
  have hxy : (extChartAt (𝓡∂ 2) x).symm y₀ = x := extChartAt_to_inv x
  have hφy : φ y₀ = R.F.chart j (R.emb x) := by simp only [hφdef, Function.comp_apply, hxy]
  -- the smooth function `h` in the chart at `x`
  have hhx : ContDiffAt ℝ ∞ (h ∘ (extChartAt (𝓡∂ 2) x).symm) y₀ := by
    have h1 := (contMDiffAt_iff.1 (hh x)).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h1
    exact h1.contDiffAt hrange
  have hψy : ψ (φ y₀) = y₀ := hs.localInverse_apply_image
  have hcomp : ContDiffAt ℝ ∞ ((h ∘ (extChartAt (𝓡∂ 2) x).symm) ∘ ψ) (φ y₀) := by
    refine ContDiffAt.comp (φ y₀) ?_ hψ
    rw [hψy]; exact hhx
  -- `extR h ∘ (chart j).symm` agrees with it near `chart j (R.emb x)`
  have hcontE : ContinuousAt (fun w => R.emb ((extChartAt (𝓡∂ 2) x).symm (ψ w))) (φ y₀) := by
    have h1 : ContinuousAt (extChartAt (𝓡∂ 2) x).symm (ψ (φ y₀)) := by
      rw [hψy]; exact continuousAt_extChartAt_symm x
    exact R.isEmbedding.continuous.continuousAt.comp (h1.comp hs.localInverse_continuousAt)
  have hsrc : (R.F.chart j).source ∈ 𝓝 (R.emb ((extChartAt (𝓡∂ 2) x).symm (ψ (φ y₀)))) := by
    rw [hψy, hxy]; exact (R.F.chart j).open_source.mem_nhds hj
  have hj' : (fun w => R.extR h ((R.F.chart j).symm w)) =ᶠ[𝓝 (φ y₀)]
      ((h ∘ (extChartAt (𝓡∂ 2) x).symm) ∘ ψ) := by
    filter_upwards [hs.eventually_right_inverse, hcontE.preimage_mem_nhds hsrc] with w hw hw'
    have e1 : (R.F.chart j).symm w = R.emb ((extChartAt (𝓡∂ 2) x).symm (ψ w)) := by
      conv_lhs => rw [← hw]
      exact (R.F.chart j).left_inv hw'
    simp only [Function.comp_apply, e1, extR_emb]
  have hJ : ContDiffAt ℝ ∞ (fun w => R.extR h ((R.F.chart j).symm w))
      (R.F.chart j (R.emb x)) := by
    rw [← hφy]; exact hcomp.congr_of_eventuallyEq hj'
  -- change of chart `i → j`
  set z₀ := R.F.chart i (R.emb x)
  have hz₀ : z₀ ∈ R.F.overlap i j :=
    ⟨(R.F.chart i).map_source hi, by
      show (R.F.chart i).symm z₀ ∈ (R.F.chart j).source
      rw [(R.F.chart i).left_inv hi]; exact hj⟩
  have hT : ContDiffAt ℝ ∞ (R.F.transition i j) z₀ := by
    have hd := R.F.differentiableOn_transition i j
    exact ((hd.contDiffOn (R.F.isOpen_overlap i j)).contDiffAt
      ((R.F.isOpen_overlap i j).mem_nhds hz₀)).restrict_scalars ℝ
  have hTz : R.F.transition i j z₀ = R.F.chart j (R.emb x) := by
    simp only [HolChartFamily.transition, z₀, (R.F.chart i).left_inv hi]
  have hJ' : ContDiffAt ℝ ∞ (fun w => R.extR h ((R.F.chart j).symm w))
      (R.F.transition i j z₀) := by rw [hTz]; exact hJ
  refine (hJ'.comp z₀ hT).congr_of_eventuallyEq ?_
  filter_upwards [(R.F.isOpen_overlap i j).mem_nhds hz₀] with z hz
  simp only [Function.comp_apply, R.F.symm_transition hz]

end EnlargedConformalRealization

/-- **Residual hypothesis (pointwise harmonic transfer, Laplacian only).** As
`SecondLemma7HarmonicPointTransfer`, without the `C²` regularity (proved,
`contDiffAt_chartRead_extR`): the chart reading of `R.extR h` has vanishing Laplacian at the chart
points of interior points of `M`. -/
def SecondLemma7HarmonicLaplaceTransfer (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∀ h : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → IsChartHarmonic c C₂ h →
          ∀ (i : R.κ) (x : M), x ∈ (𝓡∂ 2).interior M → R.emb x ∈ (R.F.chart i).source →
            Δ (fun z => R.extR h ((R.F.chart i).symm z)) (R.F.chart i (R.emb x)) = 0

/-- **The pointwise harmonic transfer from the Laplacian statement.** -/
theorem secondLemma7HarmonicPointTransfer_of_laplace
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hL : SecondLemma7HarmonicLaplaceTransfer c) : SecondLemma7HarmonicPointTransfer c := by
  intro hA hcover hbd C₂ h₂ R hE h hh hhh i x hx hi
  exact ⟨(R.contDiffAt_chartRead_extR hE hh hx hi).of_le (by norm_cast),
    hL hA hcover hbd C₂ h₂ R hE h hh hhh i x hx hi⟩

/-- **`SecondLemma7ImmersionTransfer`** from the Laplacian harmonic transfer and the pointwise
solution transfer. -/
theorem secondLemma7ImmersionTransfer_of_laplace
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicLaplaceTransfer c) (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_point (secondLemma7HarmonicPointTransfer_of_laplace hH) hS

/-- **`SecondLemma7ChartPremise`** from the Laplacian harmonic transfer and the pointwise
solution transfer. -/
theorem secondLemma7ChartPremise_of_laplace
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicLaplaceTransfer c) (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_point (secondLemma7HarmonicPointTransfer_of_laplace hH) hS

end PLaplaceGenus

#print axioms PLaplaceGenus.EnlargedConformalRealization.contDiffAt_chartRead_extR
#print axioms PLaplaceGenus.secondLemma7HarmonicPointTransfer_of_laplace
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_laplace
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_laplace
