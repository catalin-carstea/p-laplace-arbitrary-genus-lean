import SurfaceInteriorRegularityGluing
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section

open Set Filter Function MeasureTheory TauCeti
open scoped ContDiff ENNReal Gradient Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "U" => SobolevChartFamily.compatibleSubmodule (p := p)
  (toSobolevChartFamily c hc horient) hpTop
local notation "E" => ChartPlane

set_option maxHeartbeats 2500000 in
/-- An interior coordinate representative gives a local manifold representative
with the same regularity at its noncritical points. -/
theorem surfaceInterior_regularCoordinatePatch
    (u : U) (i : ι) {B : Set E} (hB : IsOpen B) (hBd : B ⊆ (c i).domain)
    (v : E → ℝ) (hv₁ : ContDiffOn ℝ 1 v B)
    (hAE : (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict B] v)
    (hv₃ : ContDiffOn ℝ 3 v (B ∩ {q | ∇ v q ≠ 0})) :
    let W := ((c i).source ∩ (c i).coordinates ⁻¹' B) ∩ ((𝓡∂ 2).interior M)
    let g := v ∘ (c i).coordinates
    IsOpen W ∧ W ⊆ (c i).source ∧ surfaceInteriorCoordinatePatch c i W = B ∧
      (W1p.value (u.val i) : E → ℝ) =ᵐ[
        volume.restrict (surfaceInteriorCoordinatePatch c i W)] g ∘ (c i).coordinates.symm ∧
      (∀ x ∈ W, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 g x) ∧
      (∀ x ∈ W, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x ≠ 0 →
        ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 g x) := by
  intro W g
  have hsrc : W ⊆ (c i).source := fun _ hx => hx.1.1
  have hcoordCont : ContinuousOn (c i).coordinates (c i).source :=
    (c i).chart.continuousOn_extend.mono (fun _ hx => by
      simpa only [OpenPartialHomeomorph.extend_source] using (c i).source_subset hx)
  have hW : IsOpen W :=
    (hcoordCont.isOpen_inter_preimage (c i).isOpen_source hB).inter
      ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  have hpatch : surfaceInteriorCoordinatePatch c i W = B := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1.1.2
    · intro q hq
      have hdom := hBd hq
      rw [← (c i).coordinates_image_source_interior (hc i)] at hdom
      obtain ⟨x, hx, rfl⟩ := hdom
      exact ⟨x, ⟨⟨⟨hx.1, hq⟩, hx.2⟩, hx.2⟩, rfl⟩
  refine ⟨hW, hsrc, hpatch, ?_, ?_, ?_⟩
  · rw [hpatch]
    filter_upwards [hAE, ae_restrict_mem hB.measurableSet] with q hq hmem
    have ht := (c i).coordinateClosure_subset_extendedTarget
      ((c i).domain_subset_coordinateClosure (hc i) (hBd hmem))
    simpa only [Function.comp_apply, g, (c i).coordinates.right_inv ht] using hq
  · intro x hx
    have h := (hv₁ _ hx.1.2).contDiffAt (hB.mem_nhds hx.1.2)
    exact h.contMDiffAt.comp x ((c i).chart.contMDiffAt_extend
      (IsManifold.subset_maximalAtlas (hc i)) ((c i).source_subset hx.1.1))
  · intro x hx hne
    have hchart : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (c i).coordinates x :=
      (c i).chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas (hc i))
        ((c i).source_subset hx.1.1)
    have hvAt := (hv₁ _ hx.1.2).contDiffAt (hB.mem_nhds hx.1.2)
    have hchain := mfderiv_comp x
      (hvAt.contMDiffAt.mdifferentiableAt (by simp))
      (hchart.mdifferentiableAt (by simp))
    have hgrad : ∇ v ((c i).coordinates x) ≠ 0 := by
      intro hz
      apply hne
      change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (v ∘ (c i).coordinates) x = 0
      rw [hchain, mfderiv_eq_fderiv, ← toDual_gradient, hz, map_zero]
      simp
    have hderiv := hv₁.continuousOn_fderiv_of_isOpen hB le_rfl
    have hgradient : ContinuousOn (∇ v) B := by
      convert (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hderiv using 1
      funext q
      simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
    have hopen : IsOpen (B ∩ {q | ∇ v q ≠ 0}) := by
      change IsOpen (B ∩ (∇ v) ⁻¹' {0}ᶜ)
      exact hgradient.isOpen_inter_preimage hB isOpen_compl_singleton
    exact ((hv₃ _ ⟨hx.1.2, hgrad⟩).contDiffAt
      (hopen.mem_nhds ⟨hx.1.2, hgrad⟩)).contMDiffAt.comp x (hchart.of_le (by simp))

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceInterior_regularCoordinatePatch
