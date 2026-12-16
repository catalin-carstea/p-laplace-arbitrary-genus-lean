import RemainderSmallFace

/-!
# `hν` for the Lemma 6 remainders, modulo the two boundary estimates of Lemma 12

`tendsto_rpow_mul_integral_faceMeasure_of_planar` : for the Lemma 6 fixed points
`r k = K_k (a + r k)` with per-chart planar data (`Dg > 7/3`), a remainder `ρ_k` on `M` split as
`ρ_k = A_k + B_k` (paper: `A_k = K_k a`, `B_k = K_k r_k`, read on `ψ(∂M)`) with
* `‖B_k‖_{L¹(faces)} ≤ c ‖r_k‖_{L¹(slices)}` (paper: `≤ c ‖T (E_k Q r_k)‖_{3/2} ≤ c' ‖r_k‖₁`),
* `|k|^{2/Dg} ‖A_k‖_{L¹(faces)} → 0` (paper: `δ⁻² K_k a → 0` in `L¹(∂)`, by the curve operator on
  the precompact set of Lemma 12 and Lemma 5's uniform decay),
gives `|k|^{2/Dg} ∫ |ρ_k| d(faceMeasure) → 0`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology
open scoped Manifold Topology ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace HolChartFamily.ParametrixData

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι' : Type*} [Fintype ι']
  {F : HolChartFamily Y ι'} {X : Set Y}
  [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) Y] {D D' : F.ParametrixData X}
  {Φ : Y → ℂ}

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    {c : ι → RelativelyCompactSurfaceChart M} [MeasurableSpace M] [BorelSpace M]

open DegeneratePhase in
theorem tendsto_rpow_mul_integral_faceMeasure_of_planar (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights) (q a : F.SliceSpace X)
    {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg : ℝ}
    (hD : 7 / 3 < Dg) (data : ∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) [CompactSpace M]
    (N : SurfaceConductivityDensity c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρp : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    {ρ A B : ℂ → M → ℂ} (hsplit : ∀ᶠ k in cobounded ℂ, ∀ x, ρ k x = A k x + B k x)
    (hρm : ∀ᶠ k in cobounded ℂ, Measurable (ρ k)) (hAm : ∀ᶠ k in cobounded ℂ, Measurable (A k))
    {cB : ℝ} (hcB : 0 ≤ cB)
    (hB : ∀ᶠ k in cobounded ℂ,
      faceL1 c (B k) ≤ ENNReal.ofReal (cB * (F.lpNormOn X 1 (sliceExt (r k))).toReal))
    (hAfin : ∀ᶠ k in cobounded ℂ, faceL1 c (A k) ≠ ⊤)
    (hA : Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * (faceL1 c (A k)).toReal) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp))
      (cobounded ℂ) (𝓝 0) :=
  tendsto_rpow_mul_integral_faceMeasure hc N hs₁ hs₂ hs₁pos ρp hsplit hρm hAm
    (fun _ => ENNReal.toReal_nonneg)
    (tendsto_lpNormOn_remainder_div_sq_of_planar hX hΦ RS RT hR q a hr hD data) hcB hB hAfin hA

end HolChartFamily.ParametrixData

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_rpow_mul_integral_faceMeasure_of_planar
