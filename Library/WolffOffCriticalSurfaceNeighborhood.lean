import WolffOffCriticalBootstrap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti Matrix
open scoped ContDiff Manifold Distributions Topology Gradient ENNReal Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- The nonzero manifold differential is open inside the C¹ solving
region. The chain rule transports the already improved planar reads. -/
theorem exists_offCriticalNeighborhood_of_local_reads
    {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {D : Opens M} {κ : M → E} (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (Dκ κ x))
    (U : ι → Opens M) (Ω : ι → Opens E)
    (hCover : (D : Set M) ⊆ ⋃ i, (U i : Set M))
    (hU : ∀ i, U i ≤ D) (hMaps : ∀ i, MapsTo κ (U i) (Ω i))
    {u : M → ℝ} (g : ι → E → ℝ) (hRead : ∀ i, EqOn u (g i ∘ κ) (U i))
    (hOne : ∀ i, ContDiffOn ℝ 1 (g i) (Ω i))
    (hReg : ∀ i, ContDiffOn ℝ n (g i) ((Ω i : Set E) ∩ {x | ∇ (g i) x ≠ 0}))
    (j : N → M) (hj : ContMDiff I I 1 j) (hjD : ∀ x, j x ∈ D)
    (hNZ : ∀ x, Dₘ (u ∘ j) x ≠ 0) :
    ∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) n u V ∧
      (∀ x ∈ V, Dₘ u x ≠ 0) := by
  have hOpen (i : ι) : IsOpen ((Ω i : Set E) ∩ {x | ∇ (g i) x ≠ 0}) := by
    have hG : ContinuousOn (∇ (g i)) (Ω i) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        ((hOne i).continuousOn_fderiv_of_isOpen (Ω i).isOpen le_rfl)
    exact hG.isOpen_inter_preimage (Ω i).isOpen isOpen_compl_singleton
  let Vᵢ (i : ι) := (U i : Set M) ∩ κ ⁻¹' ((Ω i : Set E) ∩ {q | ∇ (g i) q ≠ 0})
  have hViOpen (i : ι) : IsOpen (Vᵢ i) := (U i).isOpen.inter ((hOpen i).preimage hκ.continuous)
  have hChain (i : ι) (y : M) (hy : y ∈ U i) :
      Dₘ u y = (fderiv ℝ (g i) (κ y)).comp (Dκ κ y) := by
    have e : u =ᶠ[nhds y] g i ∘ κ := by
      filter_upwards [(U i).isOpen.mem_nhds hy] with z hz
      exact hRead i hz
    have hG := ((hOne i) (κ y) (hMaps i hy)).differentiableWithinAt (by decide)
    have hg := hG.differentiableAt ((Ω i).isOpen.mem_nhds (hMaps i hy))
    rw [e.mfderiv_eq, mfderiv_comp y hg.mdifferentiableAt ((hκ y).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  have hNZsrc (x : N) : Dₘ u (j x) ≠ 0 := by
    intro hzero
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover (hjD x))
    have hEq : u =ᶠ[nhds (j x)] g i ∘ κ := by
      filter_upwards [(U i).isOpen.mem_nhds hi] with y hy
      exact hRead i hy
    have hG := ((hOne i) (κ (j x)) (hMaps i hi)).contDiffAt
      ((Ω i).isOpen.mem_nhds (hMaps i hi))
    have hUAt : MDifferentiableAt I 𝓘(ℝ, ℝ) u (j x) := by
      exact ((hG.contMDiffAt.comp (j x) ((hκ (j x)).of_le (by simp))).congr_of_eventuallyEq hEq).mdifferentiableAt
        (by decide)
    apply hNZ x
    rw [mfderiv_comp x hUAt ((hj x).mdifferentiableAt (by decide)), hzero]
    rfl
  let V : Opens M := ⟨⋃ i, Vᵢ i, isOpen_iUnion hViOpen⟩
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hU i hi.1
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover (hjD x))
    apply mem_iUnion_of_mem i
    refine ⟨hi, hMaps i hi, fun h => hNZsrc x ?_⟩
    have hF : fderiv ℝ (g i) (κ (j x)) = 0 := by rw [← toDual_gradient, h, map_zero]
    rw [hChain i (j x) hi, hF]
    rfl
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have e : u =ᶠ[nhds y] g i ∘ κ := by
      filter_upwards [(U i).isOpen.mem_nhds hi.1] with z hz
      exact hRead i hz
    exact ((((hReg i) (κ y) hi.2).contDiffAt ((hOpen i).mem_nhds hi.2)).contMDiffAt.comp y
      ((hκ y).of_le hn)).congr_of_eventuallyEq e |>.contMDiffWithinAt
  · intro y hy hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    apply hi.2.2
    have hSurj : Surjective (Dκ κ y) := LinearMap.injective_iff_surjective.1 (hImm y)
    have hF : fderiv ℝ (g i) (κ y) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := hSurj v
      have h := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L w) (hChain i y hi.1).symm
      rw [hz] at h
      exact h
    unfold gradient
    rw [hF, map_zero]

#print axioms exists_offCriticalNeighborhood_of_local_reads
end PLaplaceGenus.Wolff
