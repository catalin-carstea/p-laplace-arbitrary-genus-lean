import PhaseGoodPoints

/-!
# Conditional caller of B5b with the phase geometry discharged

`SurfaceCGOPhaseRegular` asks, for every fixed-factor decomposition, for a partition `ρ`, a
reference metric `g` and a phase `f : M → ℂ` that is holomorphic on the conformal interior of the
determinant-one density `N`, smooth up to the boundary and locally constant at no interior point,
with CGO data at every interior point `p` such that every interior point of the fiber of `f p` is
regular (nonzero derivative in every isothermal chart) and `f p` is not a boundary value.

`surfaceCGOPhaseGoodPoints_of_regular` : `SurfaceCGOPhaseRegular → SurfaceCGOPhaseGoodPoints`
(open mapping, countable critical values and the boundary curves are supplied by
`phaseGoodPoints_data_of_not_eventually_const`), and
`fixedConformalFactorPremiseDN_of_surfaceCGOPhaseRegular` is the resulting caller of B5b.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **Remaining hypothesis, phase geometry discharged.** CGO data are required only at interior
points whose fiber consists of regular interior points and whose value is not a boundary value,
for a phase holomorphic on the conformal interior of `N`, smooth up to the boundary and locally
constant at no interior point. -/
def SurfaceCGOPhaseRegular [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] : Prop :=
  ∀ hcover : (⋃ i, (c i).innerSource) = univ, ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameWeakLinearDN hc horient C₁ C₂ →
    (∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) →
    ∀ (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ) (hN : N.IsSmooth c),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂ →
      (∀ x, 0 < s₁ x) → (∀ x, 0 < s₂ x) → (∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x) →
      C₁.IsScalarMultiple N s₁ → C₂.IsScalarMultiple N s₂ →
      (∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).det = 1) →
      ∃ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (_ : ρ.IsSubordinate (fun i => (c i).source))
        (g : SurfaceMetricInCharts c) (f : M → ℂ),
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ConformalInterior
          (OrientedSurfaceCover.of_innerSource hc horient hcover)
          (N.toInteriorConformalDensity hN hc horient) => f x.val) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f ∧
        (∀ p ∈ (𝓡∂ 2).interior M, ¬ ∀ᶠ q in 𝓝 p, f q = f p) ∧
        ∀ p ∈ (𝓡∂ 2).interior M,
          (∀ q (hq : q ∈ (𝓡∂ 2).interior M), f q = f p →
            ∀ φ ∈ atlas ℂ (ConformalInterior (OrientedSurfaceCover.of_innerSource hc horient hcover)
              (N.toInteriorConformalDensity hN hc horient)),
              ConformalInterior.mk q hq ∈ φ.source →
              deriv ((fun x : ConformalInterior
                (OrientedSurfaceCover.of_innerSource hc horient hcover)
                (N.toInteriorConformalDensity hN hc horient) => f x.val) ∘ φ.symm)
                (φ (ConformalInterior.mk q hq)) ≠ 0) →
          f p ∉ f '' (𝓡∂ 2).boundary M →
          Nonempty (SurfaceCGOAt C₁ C₂ s₁ s₂ (bulkMeasure g ρ) (faceMeasure N s₁ s₂ ρ)
            (potentialWeight g N s₁ s₂) (faceWeight N s₁ s₂ ρ) p)

/-- The phase geometry (open mapping, countable critical values, boundary curves) of
`SurfaceCGOPhaseGoodPoints` is discharged. -/
theorem surfaceCGOPhaseGoodPoints_of_regular [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] (hL : SurfaceCGOPhaseRegular hc horient) :
    SurfaceCGOPhaseGoodPoints hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  obtain ⟨ρ, hρ, g, f, hhol, hsmooth, hloc, hgood⟩ :=
    hL hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  obtain ⟨Z, n, a, b, γ, hopen, hZ, hγ, -, hreg, -⟩ :=
    phaseGoodPoints_data_of_not_eventually_const hc hcover hhol hsmooth
      (ConformalInterior.not_eventually_const_of hloc)
  refine ⟨ρ, hρ, g, f, Z, n, a, b, γ, hopen, hZ, hγ, fun p hp hpZ => ?_⟩
  obtain ⟨hfib, hbdv⟩ := hreg p hp hpZ
  exact hgood p hp hfib hbdv

include hc horient in
/-- **Conditional caller of premise B5b (DN form), phase geometry discharged.** -/
theorem fixedConformalFactorPremiseDN_of_surfaceCGOPhaseRegular [CompactSpace M]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] (root : ι)
    (hroot : (c root).center.val 0 = 0) (hL : SurfaceCGOPhaseRegular hc horient) :
    FixedConformalFactorPremiseDN hc horient :=
  fixedConformalFactorPremiseDN_of_surfaceCGOPhaseGoodPoints hc horient root hroot
    (surfaceCGOPhaseGoodPoints_of_regular hc horient hL)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceCGOPhaseGoodPoints_of_regular
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_surfaceCGOPhaseRegular
