import WolffActualRemappedSheet

noncomputable section

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- For the whole wavelength range and the same homeomorphisms used
in the estimates, the remapped windows are genuine inverse sheets of
one globally modulated coordinate map. -/
theorem exists_preparedRemappedSheets {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (κ : M → E) (b θ : ℝ → M → ℝ) (B Θ : ι → ℝ × E → ℝ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    (U : ι → Opens E) (hU : ∀ i, (U i : Set E) ⊆ (e i).target)
    (F : ℝ → ι → E ≃ₜ E) {ε : ℝ}
    (hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (F h i : E → E) =
      euclideanModulatedAdaptation hp h ((B i).curry h) ((Θ i).curry h))
    (hB : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (b h ∘ (e i).symm) ((B i).curry h) (U i))
    (hΘ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (θ h ∘ (e i).symm) ((Θ i).curry h) (U i)) :
    let Φ (h : ℝ) := globalModulatedDeveloping hp h κ (b h) (θ h)
    (∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h)) →
    (∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x)) →
    ∃ g : ℝ → ι → OpenPartialHomeomorph M E, ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      (g h i).source = (e i).symm '' (U i : Set E) ∧ (g h i).target = F h i '' (U i : Set E) ∧
      ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm ∧ EqOn (g h i) (Φ h) (g h i).source ∧
      Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
        (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source := by
  classical
  intro Φ hΦ hImm
  have hData (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) :=
    exists_actualRemappedSheet hp h c hc horient ρ hρ κ (b h) (θ h) i (e i) (he i) (hSrc i)
      (U i) (U i).isOpen (hU i) ((B i).curry h) ((Θ i).curry h) (hB h hh i) (hΘ h hh i)
      (F h i) (hF h hh i) (hΦ h hh) (hImm h hh)
  let g (h : ℝ) (i : ι) := if hh : h ∈ Ioc (0 : ℝ) ε then (hData h hh i).choose else e i
  refine ⟨g,fun h hh i => ?_⟩
  have hg : g h i = (hData h hh i).choose := dite_eq_left hh
  rw [hg]
  exact (hData h hh i).choose_spec

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedRemappedSheets
