import SecondLemma7Reduction
import SecondLemma7BridgeSurface
import SecondLemma7BridgeFace

/-!
# Lemma 7 for surface 2: the real chart bound from a Riemann-surface bridge

`SecondLemma7RealChartBound c` (the real, single-solution chart form of Lemma 7 for surface 2) is
reduced to a geometric transfer statement `SecondLemma7SurfaceBridge c`: a Riemann surface `Y`
with a finite holomorphic chart family and the fixed Lemma 7 data on `Y`, a map `ψ : M → Y` into
`MY` (frontier of `MY` only over `∂M`), fixed comparison constants `a, b ≥ 0`, the transfer of
every smooth `C₂`-harmonic `h` to a harmonic reading `hg` (`h = hg ∘ ψ`) and of every smooth real
`C₂`-solution `v` to a real solution `u` of `div (s² ∇u) = 0` with an unweighted reading `Φ₀`
comparable with `‖dv‖` in the fixed half-space charts. No weight `τ` enters the residual: the
weighted reading is `Φ = e^{-τ hg} Φ₀`.

All analysis (the twist removal with the right inverse of `∂̄`, the maximum principle, the
regularized quotients, the strictly subharmonic `ρ`, the conductivity constant) is discharged
by `exists_weighted_bound_real_solution`, with the right inverse `R` built from
`exists_parametrixData`, `dbarDenseOn` and `exists_finiteRankCorrection`; the face bound is
turned into a bound on the frontier of `MY` by `exists_innerFacePoint_of_mem_boundary`.

* `SecondLemma7SurfaceBridge` (residual) : the geometric bridge.
* `secondLemma7RealChartBound_of_surfaceBridge` : `SecondLemma7RealChartBound c` from it.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open HolChartFamily in
/-- **Residual hypothesis (the Riemann-surface bridge for Lemma 7, surface 2).** For the fixed
charts and every smooth `C₂`: a Riemann surface `Y` with a finite holomorphic chart family `F`,
the fixed Lemma 7 data on `Y` (compact `K ⊇ Ω ⊇ MY` with `Ω` preconnected open, compact
`X ⊇ MY` with `Xᶜ ≠ ∅`, open `N ⊇ X`, a metric weight `G`, `C²` readings `m` near the core slices
of `MY`, a smooth `s > 0` over `N`), a map `ψ : M → Y` into `MY` whose image contains the frontier
of `MY` only at boundary points of `M`, comparison constants `a, b ≥ 0`, and
* (harmonic transfer) every smooth `C₂`-harmonic `h` is `hg ∘ ψ` for some `hg : Y → ℝ`
  continuous on `MY` whose chart readings are harmonic over the cores of `interior MY`;
* (solution transfer) for every smooth real `C₂`-solution `v` there is a real solution `u` of
  `div (s² ∇u) = 0` on the core slices of `X`, smooth over `N`, and an unweighted reading
  `Φ₀ ≥ 0` of it (continuous on `MY`, reading `|s u_z| e^{m}` over the cores of `interior MY`)
  with `‖dv‖ ≤ a Φ₀ ∘ ψ` on every closed chart core and `Φ₀ ∘ ψ ≤ b ‖dv‖` at the inner face
  points.

No weight `τ` and no estimate on `h` or `v` beyond the fixed comparison constants enters. (Typically
`Y = ConformalOpen hA Q₂`, `ψ` the push-in into `Y`, `hg`, `u` the transports of `h`, `v`
(extended smoothly past `MY`, with `X = MY`), `Φ₀ = s |du|_g`.) -/
def SecondLemma7SurfaceBridge (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (_hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c), C₂.IsSmooth c →
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
        (_ : IsManifold 𝓘(ℂ, ℂ) ∞ Y) (_ : T2Space Y) (_ : SigmaCompactSpace Y)
        (_ : ConnectedSpace Y) (ι' : Type) (_ : Fintype ι') (F : HolChartFamily Y ι')
        (K Ω MY X N : Set Y),
        IsCompact K ∧ (Kᶜ).Nonempty ∧ F.covers K ∧ IsOpen Ω ∧ Ω ⊆ interior K ∧
        IsPreconnected Ω ∧ MY ⊆ Ω ∧ (Ω \ MY).Nonempty ∧
        IsCompact X ∧ (Xᶜ).Nonempty ∧ F.covers X ∧ IsCompact MY ∧ MY.Nonempty ∧
        (frontier MY).Nonempty ∧ MY ⊆ X ∧ IsOpen N ∧ X ⊆ N ∧
        ∃ (G : ι' → ℂ → ℝ), WeightLaw F G ∧ (∀ i, ContinuousOn (G i) (F.coreSlice X i)) ∧
          (∀ i, ContDiffOn ℝ 1 (G i) (F.interiorSlice X i)) ∧
          (∀ i, ∀ z ∈ F.coreSlice X i, 0 < G i z) ∧
          (∀ i, ∀ z ∈ F.interiorSlice X i, 0 < G i z) ∧
        ∃ (m : ι' → ℂ → ℝ) (Om : ι' → Set ℂ), (∀ i, IsOpen (Om i)) ∧
          (∀ i, F.coreSlice MY i ⊆ Om i) ∧ (∀ i, ContDiffOn ℝ 2 (m i) (Om i)) ∧
        ∃ s : Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (F.chartRead s i) (F.openSlice N i)) ∧
          (∀ p ∈ N, 0 < s p) ∧
        ∃ ψ : M → Y, (∀ x, ψ x ∈ MY) ∧
          (∀ p ∈ frontier MY, ∃ x ∈ (𝓡∂ 2).boundary M, ψ x = p) ∧
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        (∀ h : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → IsChartHarmonic c C₂ h →
          ∃ hg : Y → ℝ, (∀ x, hg (ψ x) = h x) ∧ ContinuousOn hg MY ∧
            HarmonicReading F MY (fun i z => hg ((F.chart i).symm z))) ∧
        ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
        (∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector v (c k') x) q = 0) →
        ∃ u Φ₀ : Y → ℝ, ChartSmoothOn F N u ∧ ChartSqConductivityEq F X s u ∧
          ContinuousOn Φ₀ MY ∧ (∀ p, 0 ≤ Φ₀ p) ∧
          (∀ i, ∀ z ∈ F.coreOpenSlice (interior MY) i,
            Φ₀ ((F.chart i).symm z) = ‖F.conductivityFieldRaw s u i z‖ * Real.exp (m i z)) ∧
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤ a * Φ₀ (ψ ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            Φ₀ (ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              b * ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

omit [T2Space M] in
open HolChartFamily in
/-- **`SecondLemma7RealChartBound` from the Riemann-surface bridge.** -/
theorem secondLemma7RealChartBound_of_surfaceBridge {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] [CompactSpace M] [ConnectedSpace M] (hB : SecondLemma7SurfaceBridge c) :
    SecondLemma7RealChartBound c := by
  intro hA hcover hbd C₂ h₂
  obtain ⟨Y, _, _, _, _, _, _, ι', _, F, K, Ω, MY, X, N, hK, hKc, hFK, hΩ, hΩK, hΩc, hMΩ, hM',
    hX, hXc, hF, hM, hMne, hfr, hMX, hN, hXN, G, hGlaw, hGc, hGs, hG0, hG0', m, Om, hOm, hMOm,
    hm, s, hs, hs0, ψ, hψ, hψfr, a, b, ha, hb, hharm, hsol⟩ := hB hA hcover hbd C₂ h₂
  obtain ⟨D⟩ := F.exists_parametrixData hX hF
  obtain ⟨R⟩ := D.exists_finiteRankCorrection hX (F.dbarDenseOn hX hXc hF)
  obtain ⟨E, hE, hbound⟩ := R.exists_weighted_bound_real_solution hK hKc hFK hΩ hΩK hΩc hMΩ
    hM' hX hF hM hMne hfr hMX hN hXN hGlaw hGc hGs hG0 hG0' hOm hMOm hm hs hs0
  refine ⟨a * E * b, by positivity, fun h hh hhc τ v hv hdiv S hS k q hq => ?_⟩
  obtain ⟨hg, hgψ, hgc, hgh⟩ := hharm h hh hhc
  obtain ⟨u, Φ₀, hu, hue, hΦc, hΦ0, hΦr, hcmp, hface⟩ := hsol v hv hdiv
  -- the weighted reading `Φ = e^{-τ hg} Φ₀`
  set Φ : Y → ℝ := fun p => Real.exp (-(τ * hg p)) * Φ₀ p with hΦdef
  have hΦ : WeightedReading F MY s u m (fun i z => hg ((F.chart i).symm z)) τ Φ := by
    refine ⟨?_, fun p => mul_nonneg (Real.exp_pos _).le (hΦ0 p), fun i z hz => ?_⟩
    · exact (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hgc).neg)).mul hΦc
    · simp only [hΦdef, hΦr i z hz, sub_eq_add_neg, Real.exp_add]
      ring
  have hSf : ∀ p ∈ frontier MY, Φ p ≤ b * S := by
    intro p hp
    obtain ⟨x, hxb, rfl⟩ := hψfr p hp
    obtain ⟨k', y, hky, hxy⟩ := exists_innerFacePoint_of_mem_boundary hA.mem_atlas hcover hxb
    have h1 := hface k' y hky
    have h2 := hS k' y hky
    rw [hxy] at h1 h2
    simp only [hΦdef, hgψ]
    calc Real.exp (-(τ * h x)) * Φ₀ (ψ x)
        ≤ Real.exp (-(τ * h x)) * (b * ‖surfaceChartCovector v (c k')
            (chartProductCoordinates.symm (0, y))‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = b * (Real.exp (-(τ * h x)) * ‖surfaceChartCovector v (c k')
            (chartProductCoordinates.symm (0, y))‖) := by ring
      _ ≤ b * S := mul_le_mul_of_nonneg_left h2 hb
  set x := (c k).coordinates.symm q
  have h1 := hbound τ _ u Φ hgh hu hue hΦ (b * S) hSf (ψ x) (hψ x)
  simp only [hΦdef, hgψ] at h1
  calc Real.exp (-(τ * h x)) * ‖surfaceChartCovector v (c k) q‖
      ≤ Real.exp (-(τ * h x)) * (a * Φ₀ (ψ x)) :=
        mul_le_mul_of_nonneg_left (hcmp k q hq) (Real.exp_pos _).le
    _ = a * (Real.exp (-(τ * h x)) * Φ₀ (ψ x)) := by ring
    _ ≤ a * (E * (b * S)) := mul_le_mul_of_nonneg_left h1 ha
    _ = a * E * b * S := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7RealChartBound_of_surfaceBridge
