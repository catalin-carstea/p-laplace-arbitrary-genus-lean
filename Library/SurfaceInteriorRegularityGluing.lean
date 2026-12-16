import SurfaceLocalRepresentative

noncomputable section

open Set Filter Function MeasureTheory TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "E" => ChartPlane

set_option maxHeartbeats 2000000 in
/-- Compatible local representatives glue to a single C¹ interior function.
Local C³ regularity at noncritical points transfers to that same function. -/
theorem exists_surfaceInterior_regular_of_localRepresentatives
    (u : U) (idx : κ → ι) (W : κ → Set M) (g : κ → M → ℝ)
    (hW : ∀ k, IsOpen (W k)) (hWc : ∀ k, W k ⊆ (c (idx k)).source)
    (hcover : (⋃ k, W k) = ((𝓡∂ 2).interior M))
    (hg : ∀ k, (W1p.value (u.val (idx k)) : E → ℝ) =ᵐ[
      volume.restrict (surfaceInteriorCoordinatePatch c (idx k) (W k))]
      g k ∘ (c (idx k)).coordinates.symm)
    (hg₁ : ∀ k x, x ∈ W k → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 (g k) x)
    (hg₃ : ∀ k x, x ∈ W k → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (g k) x ≠ 0 →
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 (g k) x) :
    ∃ f : M → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f ((𝓡∂ 2).interior M) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 f {x | x ∈ ((𝓡∂ 2).interior M) ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0} ∧
      ∀ k, EqOn f (g k) (W k) := by
  classical
  have hWS (k : κ) : W k ⊆ ((𝓡∂ 2).interior M) := by rw [← hcover]; exact subset_iUnion W k
  have hmem (x : M) (hx : x ∈ ((𝓡∂ 2).interior M)) : ∃ k, x ∈ W k := by
    rw [← hcover] at hx
    exact mem_iUnion.mp hx
  have hgC (k : κ) : ContinuousOn (g k) (W k) :=
    fun x hx => (hg₁ k x hx).continuousAt.continuousWithinAt
  have heq := localRepresentatives_eq_on_interior c hc horient hpTop u idx W g hW hWc hgC hg
  let f (x : M) := if hx : x ∈ ((𝓡∂ 2).interior M) then g (Classical.choose (hmem x hx)) x else 0
  have hf (k : κ) : EqOn f (g k) (W k) := by
    intro x hx
    let hxS := hWS k hx
    rw [show f x = g (Classical.choose (hmem x hxS)) x by simp only [f, dite_eq_left hxS]]
    exact heq _ k x (Classical.choose_spec (hmem x hxS)) hx hxS
  have hE (k : κ) (x : M) (hx : x ∈ W k) : f =ᶠ[𝓝 x] g k := by
    filter_upwards [(hW k).mem_nhds hx] with y hy
    exact hf k hy
  refine ⟨f,?_,?_,hf⟩
  · intro x hx
    obtain ⟨k,hk⟩ := hmem x hx
    exact ((hg₁ k x hk).congr_of_eventuallyEq (hE k x hk)).contMDiffWithinAt
  · rintro x ⟨hx,hx₀⟩
    obtain ⟨k,hk⟩ := hmem x hx
    have hfg := (hE k x hk).mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
    have hne : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (g k) x ≠ 0 := by
      rwa [hfg] at hx₀
    exact ((hg₃ k x hk hne).congr_of_eventuallyEq (hE k x hk)).contMDiffWithinAt

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceInterior_regular_of_localRepresentatives
