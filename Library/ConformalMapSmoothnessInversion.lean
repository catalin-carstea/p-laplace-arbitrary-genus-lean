import SurfacePushInExtendSeeley
import ConformalMapSmoothnessCriterion

/-!
# Local inversion up to the boundary

`contMDiffAt_of_localCoordinate`: let `M'` be a smooth manifold modelled on `EuclideanHalfSpace 2`
and `ℓ : M' → F` a smooth map whose chart reading at `y = Φ x` has an invertible derivative
within the half-space. If `Φ` is continuous at `x` and `ℓ ∘ Φ` is smooth at `x`, then `Φ` is
smooth at `x`.

This is the "local inversion" sentence of Lemma 10 of `inverse-uniqueness.tex`. At boundary
points the chart reading of `ℓ` is only smooth on the closed half-space; it is extended across
the flat face by Seeley's extension (`exists_contDiffOn_smoothChartExtension`), and the ordinary
inverse function theorem is applied to the extension.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- **Smooth extension across the boundary of the model half-space.** A map smooth on a
neighbourhood of `q` within `range (𝓡∂ 2)` agrees on that range near `q` with a map smooth on a
neighbourhood of `q` in the plane. -/
theorem exists_contDiffOn_extension_range
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E₂ → F} {t : Set E₂} {q : E₂} (hq : q ∈ range (𝓡∂ 2))
    (ht : t ∈ 𝓝[range (𝓡∂ 2)] q) (hg : ContDiffOn ℝ ∞ g t) :
    ∃ U : Set E₂, IsOpen U ∧ q ∈ U ∧ ∃ G : E₂ → F, ContDiffOn ℝ ∞ G U ∧
      EqOn G g (U ∩ range (𝓡∂ 2)) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hq ht ⊢
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhdsWithin_iff.1 ht
  have hq0 : 0 ≤ q 0 := hq
  rcases hq0.lt_or_eq with hpos | hzero
  · -- interior point: the half-space is a neighbourhood of `q`
    refine ⟨ball q R ∩ {x : E₂ | 0 < x 0}, ?_, ⟨mem_ball_self hR, hpos⟩, g, ?_, ?_⟩
    · exact isOpen_ball.inter (isOpen_lt continuous_const
        ((EuclideanSpace.proj (0 : Fin 2)).continuous))
    · exact hg.mono fun x hx => hRt ⟨hx.1, (show (0 : ℝ) < x 0 from hx.2).le⟩
    · exact fun _ _ => rfl
  · -- boundary point: Seeley extension across the flat face
    have hR2 : 0 < R / 2 := half_pos hR
    have hsub : closedBall q (R / 2) ∩ {x : E₂ | 0 ≤ (x - q) 0} ⊆ t := by
      intro x hx
      refine hRt ⟨closedBall_subset_ball (half_lt_self hR) hx.1, ?_⟩
      have : (x - q) 0 = x 0 - q 0 := rfl
      have h2 := hx.2
      simp only [mem_ofPred_eq, this, ← hzero, sub_zero] at h2
      exact h2
    obtain ⟨U, hU, hqU, -, G, hG, hGg⟩ :=
      exists_contDiffOn_smoothChartExtension (F := F) q hR2 (hg.mono hsub)
    refine ⟨U, hU, hqU, G, hG, ?_⟩
    intro x hx
    refine hGg ⟨hx.1, ?_⟩
    have : (x - q) 0 = x 0 - q 0 := rfl
    simp only [mem_ofPred_eq, this, ← hzero, sub_zero]
    exact hx.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 2) M']
  [IsManifold (𝓡∂ 2) ∞ M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Local inversion up to the boundary.** If `ℓ : M' → F` is smooth with invertible chart
derivative at `Φ x` (within the half-space), `Φ` is continuous at `x` and `ℓ ∘ Φ` is smooth at
`x`, then `Φ` is smooth at `x`. -/
theorem contMDiffAt_of_localCoordinate {Φ : M → M'} {x : M} (hc : ContinuousAt Φ x)
    {ℓ : M' → F} (hℓ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ ℓ) (A : E₂ ≃L[ℝ] F)
    (hA : HasFDerivWithinAt (ℓ ∘ (extChartAt (𝓡∂ 2) (Φ x)).symm) (A : E₂ →L[ℝ] F)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) (Φ x) (Φ x)))
    (hℓΦ : ContMDiffAt I 𝓘(ℝ, F) ∞ (ℓ ∘ Φ) x) :
    ContMDiffAt I (𝓡∂ 2) ∞ Φ x := by
  set y := Φ x with hy
  set e := extChartAt (𝓡∂ 2) y with he
  set q := e y with hqdef
  set g : E₂ → F := ℓ ∘ e.symm with hgdef
  have hg : ContDiffOn ℝ ∞ g e.target :=
    contMDiffOn_iff_contDiffOn.1 (hℓ.comp_contMDiffOn (contMDiffOn_extChartAt_symm y))
  have hqr : q ∈ range (𝓡∂ 2) := extChartAt_target_subset_range y (mem_extChartAt_target y)
  obtain ⟨U, hUo, hqU, G, hG, hGg⟩ :=
    exists_contDiffOn_extension_range hqr (extChartAt_target_mem_nhdsWithin y) hg
  have hGq : ContDiffAt ℝ ∞ G q := hG.contDiffAt (hUo.mem_nhds hqU)
  have hGgq : G q = g q := hGg ⟨hqU, hqr⟩
  -- the derivative of the extension is `A`
  have hev : G =ᶠ[𝓝[range (𝓡∂ 2)] q] g := by
    filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ 2)) (hUo.mem_nhds hqU),
      self_mem_nhdsWithin] with p hp _
    exact hGg ⟨hp.2, hp.1⟩
  have hAG : HasFDerivWithinAt G (A : E₂ →L[ℝ] F) (range (𝓡∂ 2)) q :=
    hA.congr_of_eventuallyEq hev hGgq
  have hGd : HasFDerivAt G (fderiv ℝ G q) q :=
    (hGq.differentiableAt (by simp)).hasFDerivAt
  have hfd : fderiv ℝ G q = (A : E₂ →L[ℝ] F) :=
    ((𝓡∂ 2).uniqueDiffOn q hqr).eq hGd.hasFDerivWithinAt hAG
  rw [hfd] at hGd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Ginv := hGq.localInverse hGd hn with hGinv
  have hGinvd : ContDiffAt ℝ ∞ Ginv (G q) := hGq.to_localInverse hGd hn
  have hleft : ∀ᶠ p in 𝓝 q, Ginv (G p) = p :=
    (hGq.hasStrictFDerivAt hGd hn).eventually_left_inverse
  -- the chart reading of `Φ`
  have hw : ContinuousAt (fun z => e (Φ z)) x :=
    (continuousAt_extChartAt y).comp hc
  have hsrc : ∀ᶠ z in 𝓝 x, Φ z ∈ e.source :=
    hc.preimage_mem_nhds (extChartAt_source_mem_nhds y)
  have hU' : ∀ᶠ z in 𝓝 x, e (Φ z) ∈ U := hw.preimage_mem_nhds (hUo.mem_nhds hqU)
  have hleft' : ∀ᶠ z in 𝓝 x, Ginv (G (e (Φ z))) = e (Φ z) := hw.eventually hleft
  have heq : (e ∘ Φ) =ᶠ[𝓝 x] Ginv ∘ (ℓ ∘ Φ) := by
    filter_upwards [hsrc, hU', hleft'] with z hz hzU hzl
    have hr : e (Φ z) ∈ range (𝓡∂ 2) := by
      rw [he, extChartAt_coe]
      exact mem_range_self _
    have h1 : G (e (Φ z)) = ℓ (Φ z) := by
      rw [hGg ⟨hzU, hr⟩, hgdef, Function.comp_apply, e.left_inv hz]
    simp only [Function.comp_apply, ← h1, hzl]
  have hGqℓ : G q = (ℓ ∘ Φ) x := by
    rw [hGgq, hgdef, Function.comp_apply, Function.comp_apply, hqdef, ← hy,
      e.left_inv (mem_extChartAt_source y)]
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  have hcomp : ContMDiffAt I 𝓘(ℝ, E₂) ∞ (Ginv ∘ (ℓ ∘ Φ)) x := by
    rw [hGqℓ] at hGinvd
    exact hGinvd.comp_contMDiffAt hℓΦ
  exact hcomp.congr_of_eventuallyEq heq

/-- **Smoothness from local coordinates.** A continuous map `Φ : M → M'` such that every
`x` admits a smooth `ℓ : M' → F` with invertible chart derivative at `Φ x` and `ℓ ∘ Φ` smooth
at `x` is smooth. -/
theorem contMDiff_of_localCoordinates {Φ : M → M'} (hc : Continuous Φ)
    (h : ∀ x, ∃ ℓ : M' → F, ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ ℓ ∧
      (∃ A : E₂ ≃L[ℝ] F, HasFDerivWithinAt (ℓ ∘ (extChartAt (𝓡∂ 2) (Φ x)).symm)
        (A : E₂ →L[ℝ] F) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) (Φ x) (Φ x))) ∧
      ContMDiffAt I 𝓘(ℝ, F) ∞ (ℓ ∘ Φ) x) :
    ContMDiff I (𝓡∂ 2) ∞ Φ := by
  intro x
  obtain ⟨ℓ, hℓ, ⟨A, hA⟩, hℓΦ⟩ := h x
  exact contMDiffAt_of_localCoordinate hc.continuousAt hℓ A hA hℓΦ

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_extension_range
#print axioms PLaplaceGenus.contMDiffAt_of_localCoordinate
#print axioms PLaplaceGenus.contMDiff_of_localCoordinates
