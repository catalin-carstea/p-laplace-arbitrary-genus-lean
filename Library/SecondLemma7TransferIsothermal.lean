import SecondLemma7TransferInverse
import SurfaceTransportDNDivergence

/-!
# Lemma 7 for surface 2: `C₂`-harmonic functions read harmonically in isothermal charts

For an isothermal chart datum `D` of the interior conformal density of `C₂` and a smooth
`C₂`-harmonic `h`, the isothermal reading `w ↦ h (coords⁻¹ (chartComplexIso⁻¹ (D.map⁻¹ w)))` is
harmonic on `D.map.symm ⁻¹' ball D.center D.radius` (`IsothermalChartData.chartDivergence_eq_real`:
the chart divergence is `det P · re (4 ∂∂̄ ·)` of the reading).

* `isothermalReading`, `contDiffAt_isothermalReading`, `laplacian_isothermalReading_eq_zero`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- The isothermal reading of a real function in an isothermal chart datum. -/
def isothermalReading {N : InteriorConformalDensity c} (D : IsothermalChartData N) (h : M → ℝ)
    (w : ℂ) : ℝ :=
  h ((c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm w)))

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem isothermalReading_eq_re {N : InteriorConformalDensity c} (D : IsothermalChartData N)
    (h : M → ℝ) : isothermalReading D h = fun w => (D.reading (fun x => (h x : ℂ)) w).re := by
  funext w; simp [isothermalReading, IsothermalChartData.reading]

theorem contDiffAt_isothermalReading (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {N : InteriorConformalDensity c} (D : IsothermalChartData N) {h : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) {w : ℂ} (hw : D.map.symm w ∈ ball D.center D.radius) :
    ContDiffAt ℝ 2 (isothermalReading D h) w := by
  have hhC : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => (h x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp_contMDiff hh
  set q := chartComplexIso.symm (D.map.symm w)
  have hq : chartComplexIso q ∈ ball D.center D.radius := by simpa [q] using hw
  have hwq : D.map (chartComplexIso q) = w := by simp [q]
  have h1 := D.contDiffAt_reading hc hhC hq
  rw [hwq] at h1
  rw [isothermalReading_eq_re]
  exact Complex.reCLM.contDiff.contDiffAt.comp w h1

/-- **Isothermal readings of `C₂`-harmonic functions have vanishing Laplacian.** -/
theorem laplacian_isothermalReading_eq_zero (hA : OrientedSurfaceCover c)
    (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c)
    (D : IsothermalChartData (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient))
    {h : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hhh : IsChartHarmonic c C₂ h) {w : ℂ}
    (hw : D.map.symm w ∈ ball D.center D.radius) :
    Δ (isothermalReading D h) w = 0 := by
  have hc := hA.mem_atlas
  set q := chartComplexIso.symm (D.map.symm w)
  have hq : chartComplexIso q ∈ ball D.center D.radius := by simpa [q] using hw
  have hwq : D.map (chartComplexIso q) = w := by simp [q]
  have hqd : q ∈ (c D.idx).domain := by simpa [q] using D.ball_subset _ hw
  have key := D.chartDivergence_eq_real hc hh hq
  have hzero : chartDivergence (fun y =>
      (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient).coeff D.idx y *ᵥ
        chartGrad (h ∘ (c D.idx).coordinates.symm) y) q = 0 := by
    rw [← hhh D.idx q hqd]
    refine chartDivergence_congr ?_
    filter_upwards [(c D.idx).domain.isOpen.mem_nhds hqd] with y hy
    rw [surfaceChartCovector_eq_chartGrad hc hh hy]
    rfl
  rw [hzero, hwq] at key
  have hdet : 0 < (complexRealJacobian (fderiv ℝ D.map (chartComplexIso q))).det :=
    (D.isothermal_coord hq).1
  have hre : (4 * dz (dzbar (fun z => (h ((c D.idx).coordinates.symm
      (chartComplexIso.symm (D.map.symm z))) : ℂ))) w).re = 0 := by
    rcases mul_eq_zero.1 key.symm with h0 | h0
    · exact absurd h0 hdet.ne'
    · exact h0
  have hC2 : ContDiffAt ℝ 2 (isothermalReading D h) w := contDiffAt_isothermalReading hc D hh hw
  have hG : (fun z => (h ((c D.idx).coordinates.symm
      (chartComplexIso.symm (D.map.symm z))) : ℂ)) =
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ isothermalReading D h := by
    funext z; simp [isothermalReading]
  have hGc : ContDiffAt ℝ 2 ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ isothermalReading D h) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hC2
  rw [hG, four_dz_dzbar_eq_laplacian hGc, hC2.laplacian_CLM_comp_left] at hre
  simpa using hre

end PLaplaceGenus

#print axioms PLaplaceGenus.laplacian_isothermalReading_eq_zero
