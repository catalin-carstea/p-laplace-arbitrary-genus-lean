import SurfaceDevelopingCompactPatchExtension
import SurfaceForcingRegularPlacement
import SurfaceForcingFiniteCover
import SurfaceForcingLocalGraphPatch

noncomputable section

set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "ν" D => (Measure.restrict (surfaceDevelopingAreaMeasure c κ ρ) D)

include hc horient hκ hImm hρ in
/-- The fixed forcing extension for a compactly contained smooth source
domain. A local defining function gives exactly the sign description used
in each boundary chart. The operator is independent of the semiclassical
scale. -/
theorem surfaceDeveloping_exists_forcingExtension_of_regular_domain
    {D₁ D : Set M} (hD₁ : IsOpen D₁) (hD : IsOpen D)
    (hCompact : IsCompact (closure D₁)) (hCompactIn : closure D₁ ⊆ D)
    (Ω U A : ι → Opens E)
    (hAdomain : ∀ i, (A i : Set E) ⊆ (c i).domain)
    (hΩ : ∀ i q, q ∈ A i → (q ∈ Ω i ↔ (c i).coordinates.symm q ∈ D₁))
    (hReg : ∀ x ∈ closure D₁, ∃ i q,
      q ∈ A i ∧ (c i).coordinates.symm q = x ∧ ForcingDomainRegularAt (Ω i) q)
    (KU : ι → Set E) (hKU : ∀ i, IsCompact (KU i))
    (hUK : ∀ i, (U i : Set E) ⊆ KU i) (hKc : ∀ i, KU i ⊆ (c i).domain)
    (hUD : ∀ i, (c i).coordinates.symm '' (U i : Set E) ⊆ D)
    (J : ∀ i, Lp ℝ 2 (ν D₁) →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ i u, (J i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (u : M → ℝ) ∘ (c i).coordinates.symm)
    (J' : ∀ i, Lp ℝ 2 (ν D) →L[ℝ] ChartValue (U i))
    (hJ' : ∀ i u, (J' i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)]
      (u : M → ℝ) ∘ (c i).coordinates.symm) :
    ∃ (C : ℝ) (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph U 2 J'),
      0 ≤ C ∧
      (∀ f, lpMeasureRestrictionL
        (Measure.restrict_mono_set (surfaceDevelopingAreaMeasure c κ ρ)
          (subset_closure.trans hCompactIn)) (Ext f).val.1 = f.val.1) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ f,
        Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤ C * Real.sqrt (chartSobolevGraphNormSq h f) := by
  classical
  let S := closure D₁
  have hLocal (x : S) := exists_surfaceForcing_regular_placement c hc A hAdomain
    hD (hCompactIn x.property) (hReg x.val x.property)
  choose i B K hmem hK hBK hKA hBD hPlace using hLocal
  have hKd (x : S) := (hKA x).trans (hAdomain (i x))
  have hBA (x : S) := (hBK x).trans (hKA x)
  have hBd (x : S) := (hBK x).trans (hKd x)
  let W (x : S) := (c (i x)).coordinates.symm '' (B x : Set E)
  have hW (x : S) : IsOpen (W x) :=
    isOpen_surfaceCoordinateInverse_image (c (i x)) (hc (i x)) (B x).isOpen (hBd x)
  have hWComp (x : S) : ∃ P, IsCompact P ∧ W x ⊆ P := by
    let C := c (i x)
    refine ⟨C.coordinates.symm '' K x, ?_, image_mono (hBK x)⟩
    exact (hK x).image_of_continuousOn (C.continuousOn_coordinateClosure_inverse.mono
      ((hKd x).trans (C.domain_subset_coordinateClosure (hc (i x)))))
  obtain ⟨s, χ, hχ, hχc⟩ := exists_surfaceForcing_finite_subordinate D₁ hCompact W hW hmem hWComp
  let j (p : s) := i p.val
  let B₀ (p : s) := B p.val
  let B₁ (p : s) := B₀ p ⊓ Ω (j p)
  have hB₁B (p : s) : B₁ p ≤ B₀ p := inf_le_left
  have hImage (p : s) : (c (j p)).coordinates.symm '' (B₁ p : Set E) =
      (c (j p)).coordinates.symm '' (B₀ p : Set E) ∩ D₁ := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      change q ∈ (B₀ p : Set E) ∩ (Ω (j p) : Set E) at hq
      exact ⟨mem_image_of_mem _ hq.1, (hΩ (j p) q (hBA p.val hq.1)).mp hq.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hy⟩
      exact ⟨q, ⟨hq, (hΩ (j p) q (hBA p.val hq)).mpr hy⟩, rfl⟩
  have hPatch (p : s) := surfaceDeveloping_exists_localGraphForcingPatch c hc κ ρ
    (J := J) (j p) (hJ (j p)) (hK p.val) (hBK p.val) (hBd p.val) (hPlace p.val)
    (χ p).contMDiff (hχc p) (hχ p)
  choose C₀ K₀ P hC₀ hK₀ hK₀B hValue hSupp hNorm using hPatch
  exact surfaceDeveloping_exists_forcingExtension_of_compact_patches c hc horient κ hκ hImm ρ hρ
    hD₁.measurableSet (subset_closure.trans hCompactIn) subset_closure
    Ω U KU hKU hUK hKc hUD J J' hJ'
    j B₀ B₁ (fun p => K p.val) K₀
    (fun p => hK p.val) hK₀ (fun p => hBK p.val) (fun p => hKd p.val) hK₀B hB₁B
    (fun p => hBD p.val) hImage χ hχ P (fun p => ⟨C₀ p, hC₀ p, hNorm p⟩) hSupp hValue

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_exists_forcingExtension_of_regular_domain
