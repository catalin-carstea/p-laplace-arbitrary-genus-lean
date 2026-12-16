import ScalarRecoveryMeasureCaller
import CurveImageNull

/-!
# Density of good points for Lemma 13 on the surface

A point `p ∈ M°` is good for a phase `f : M → ℂ` when `f p` avoids a set of bad values `Bad`
with empty interior: the countable set `Z` of critical values of `f` on `M°` together with the
images of finitely many `C¹` curves (the image of `∂M` under `f`). For such `p` the fiber
`f⁻¹(f p)` consists of regular interior points (finite by compactness), which is what the
fiber-disk data of `GaussianLocalizationCore` need.

* `mem_closure_goodPoints` : if `f` is an open map on the open set `V` (e.g. a nonconstant
  holomorphic function on each component of `M°`, in the complex structure of
  `ConformalInterior`) and `Bad` has empty interior, then `{p ∈ V | f p ∉ Bad}` is dense in `V`.
  This is `dense_preimage_compl_of_isOpenMap` transferred from `ℂ` to any space.
* `mem_closure_goodPoints_curves` : the same with `Bad = Z ∪ ⋃ curves` (`CurveImageNull`).
* `SurfaceCGOPhaseGoodPoints` : the remaining hypothesis with the density discharged: a phase
  `f`, open on `M°`, a countable `Z` and finitely many `C¹` curves, and CGO data at every interior
  point whose value avoids them.
* `surfaceCGOGoodPoints_of_phase`, `fixedConformalFactorPremiseDN_of_surfaceCGOPhaseGoodPoints`.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-- **Density of good points.** Points of an open set `V` at which an open map avoids a set with
empty interior are dense in `V`. -/
theorem mem_closure_goodPoints {Y : Type*} [TopologicalSpace Y] {V : Set Y} (hV : IsOpen V)
    {f : Y → ℂ} (hf : ∀ U ⊆ V, IsOpen U → IsOpen (f '' U)) {Bad : Set ℂ}
    (hBad : interior Bad = ∅) : ∀ x ∈ V, x ∈ closure {p | p ∈ V ∧ f p ∉ Bad} := by
  intro p hp
  rw [_root_.mem_closure_iff]
  intro U hU hpU
  have hopen := hf (U ∩ V) inter_subset_right (hU.inter hV)
  by_contra hne
  have hsub : f '' (U ∩ V) ⊆ Bad := by
    rintro _ ⟨q, hq, rfl⟩
    by_contra hqN
    exact hne ⟨q, hq.1, hq.2, hqN⟩
  have : f '' (U ∩ V) ⊆ interior Bad := interior_maximal hsub hopen
  rw [hBad] at this
  exact (this ⟨p, ⟨hpU, hp⟩, rfl⟩ : f p ∈ (∅ : Set ℂ))

/-- Density of good points for bad values a countable set and finitely many `C¹` curves. -/
theorem mem_closure_goodPoints_curves {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (hV : IsOpen V) {f : Y → ℂ} (hf : ∀ U ⊆ V, IsOpen U → IsOpen (f '' U)) {Z : Set ℂ}
    (hZ : Z.Countable) {κ : Type*} (s : Finset κ) (a b : κ → ℝ) (γ : κ → ℝ → ℂ)
    (hγ : ∀ i ∈ s, ContDiffOn ℝ 1 (γ i) (Icc (a i) (b i))) :
    ∀ x ∈ V, x ∈ closure {p | p ∈ V ∧ f p ∉ Z ∪ ⋃ i ∈ s, γ i '' Icc (a i) (b i)} :=
  mem_closure_goodPoints hV hf (interior_countable_union_curves_eq_empty hZ s a b γ hγ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **Remaining hypothesis, density discharged.** For every fixed-factor decomposition there are
a partition `ρ`, a reference metric `g`, a phase `f : M → ℂ` that is an open map on `M°`, a
countable set `Z` (critical values) and finitely many `C¹` curves (covering `f(∂M)`), such that
CGO data exist at every interior point `p` whose value `f p` avoids `Z` and the curves. -/
def SurfaceCGOPhaseGoodPoints [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameWeakLinearDN hc horient C₁ C₂ →
    (∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) →
    ∀ (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ), N.IsSmooth c →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂ →
      (∀ x, 0 < s₁ x) → (∀ x, 0 < s₂ x) → (∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x) →
      C₁.IsScalarMultiple N s₁ → C₂.IsScalarMultiple N s₂ →
      (∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).det = 1) →
      ∃ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (_ : ρ.IsSubordinate (fun i => (c i).source))
        (g : SurfaceMetricInCharts c) (f : M → ℂ) (Z : Set ℂ) (n : ℕ) (a b : Fin n → ℝ)
        (γ : Fin n → ℝ → ℂ),
        (∀ U ⊆ (𝓡∂ 2).interior M, IsOpen U → IsOpen (f '' U)) ∧ Z.Countable ∧
        (∀ i, ContDiffOn ℝ 1 (γ i) (Icc (a i) (b i))) ∧
        ∀ p ∈ (𝓡∂ 2).interior M, f p ∉ Z ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)),
            γ i '' Icc (a i) (b i) →
          Nonempty (SurfaceCGOAt C₁ C₂ s₁ s₂ (bulkMeasure g ρ) (faceMeasure N s₁ s₂ ρ)
            (potentialWeight g N s₁ s₂) (faceWeight N s₁ s₂ ρ) p)

/-- The density field of `SurfaceCGOGoodPoints` is discharged. -/
theorem surfaceCGOGoodPoints_of_phase [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
    (hL : SurfaceCGOPhaseGoodPoints hc horient) : SurfaceCGOGoodPoints hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  obtain ⟨ρ, hρ, g, f, Z, n, a, b, γ, hf, hZ, hγ, hgood⟩ :=
    hL hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  have hV : IsOpen ((𝓡∂ 2).interior M) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  exact ⟨ρ, hρ, g, _, mem_closure_goodPoints_curves hV hf hZ Finset.univ a b γ
    (fun i _ => hγ i), fun p hp => hgood p hp.1 hp.2⟩

include hc horient in
/-- **Refined conditional caller of premise B5b (DN form), density discharged.** -/
theorem fixedConformalFactorPremiseDN_of_surfaceCGOPhaseGoodPoints [CompactSpace M]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] (root : ι)
    (hroot : (c root).center.val 0 = 0) (hL : SurfaceCGOPhaseGoodPoints hc horient) :
    FixedConformalFactorPremiseDN hc horient :=
  fixedConformalFactorPremiseDN_of_surfaceCGOGoodPoints hc horient root hroot
    (surfaceCGOGoodPoints_of_phase hc horient hL)

end PLaplaceGenus

#print axioms PLaplaceGenus.mem_closure_goodPoints
#print axioms PLaplaceGenus.mem_closure_goodPoints_curves
#print axioms PLaplaceGenus.surfaceCGOGoodPoints_of_phase
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_surfaceCGOPhaseGoodPoints
