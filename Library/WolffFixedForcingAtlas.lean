import WolffForcingSublevelRegularity
import WolffLocalDevelopingArea

noncomputable section

open Filter Function Metric Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "I" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Use the fixed reference charts already covering the carrier. Their
half-radius parts intersect the outer domain in fixed relatively
compact Euclidean windows. The same windows see the true inner
regular sublevel. -/
theorem exists_fixedForcingWindows
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (f : M → ℝ) (hf : ContMDiff I IR ∞ f) (a : ℝ)
    {D : Set M} (hD : IsOpen D) (hDcompact : IsCompact (closure D))
    (hDInt : closure D ⊆ (I).interior M)
    (hIn : closure {x | f x < a} ⊆ D)
    (hReg : ∀ x, f x = a → mfderiv I IR f x ≠ 0) :
    ∃ (Ω U : ι → Opens E) (K : ι → Set E),
      (∀ i, IsCompact (K i) ∧ (U i : Set E) ⊆ K i ∧ K i ⊆ (c i).domain ∧
        (c i).coordinates.symm '' (U i : Set E) ⊆ D) ∧
      (∀ i q, q ∈ U i → (q ∈ Ω i ↔ f ((c i).coordinates.symm q) < a)) ∧
      (∀ i, Ω i ≤ U i) ∧
      ∀ x ∈ closure {x | f x < a}, ∃ i q, q ∈ U i ∧
        (c i).coordinates.symm q = x ∧ ForcingDomainRegularAt (Ω i) q := by
  let B (i : ι) := referenceInteriorBranch (c i) (hc i)
  let W (i : ι) := (c i).innerSource ∩ D
  have hW (i : ι) : IsOpen (W i) := (c i).isOpen_innerSource.inter hD
  have hWs (i : ι) : W i ⊆ (B i).source := fun _ hx =>
    ⟨(c i).innerSource_subset_source hx.1,hDInt (subset_closure hx.2)⟩
  let U (i : ι) : Opens E := ⟨B i '' W i,(B i).isOpen_image_of_subset_source (hW i) (hWs i)⟩
  have hUt (i : ι) : (U i : Set E) ⊆ (B i).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (B i).map_source (hWs i hx)
  let K₀ (i : ι) := (Subtype.val : H → E) ⁻¹'
    closedBall (c i).center.val ((c i).radius / 2)
  have hK₀ (i : ι) : IsCompact (K₀ i) := by
    have hclosed : IsClosed {x : E | 0 ≤ x 0} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  have hK₀t (i : ι) : K₀ i ⊆ (c i).chart.target := fun _ hx =>
    (c i).closedBall_subset_target (closedBall_subset_closedBall (half_le_self (c i).radius_pos.le) hx)
  let K₁ (i : ι) := (c i).chart.symm '' (K₀ i) ∩ closure D
  have hK₁ (i : ι) : IsCompact (K₁ i) :=
    hDcompact.inter_left
      ((hK₀ i).image_of_continuousOn ((c i).chart.symm.continuousOn.mono (hK₀t i))).isClosed
  have hK₁s (i : ι) : K₁ i ⊆ (B i).source := by
    rintro _ ⟨⟨q,hq,rfl⟩,hDq⟩
    refine ⟨⟨q,?_ ,rfl⟩,hDInt hDq⟩
    exact closedBall_subset_ball (half_lt_self (c i).radius_pos) hq
  have hWK (i : ι) : W i ⊆ K₁ i := by
    rintro x ⟨⟨q,hq,rfl⟩,hx⟩
    exact ⟨⟨q,ball_subset_closedBall hq,rfl⟩,subset_closure hx⟩
  let K (i : ι) := B i '' K₁ i
  let Ω (i : ι) : Opens E :=
    ⟨(U i : Set E) ∩ (B i).symm ⁻¹' {x | f x < a}, by
      have ho : IsOpen {x | f x < a} := isOpen_lt hf.continuous continuous_const
      have heq : (U i : Set E) ∩ (B i).symm ⁻¹' {x | f x < a} =
          (U i : Set E) ∩ ((B i).target ∩ (B i).symm ⁻¹' {x | f x < a}) := by
        rw [← inter_assoc,inter_eq_left.mpr (hUt i)]
      rw [heq]
      exact (U i).isOpen.inter ((B i).isOpen_inter_preimage_symm ho)⟩
  have hO (i : ι) (q : E) (hq : q ∈ U i) :
      q ∈ Ω i ↔ f ((c i).coordinates.symm q) < a := by
    change q ∈ (U i : Set E) ∩ (B i).symm ⁻¹' {x | f x < a} ↔ _
    exact and_iff_right hq
  refine ⟨Ω,U,K,fun i => ⟨(hK₁ i).image_of_continuousOn ((B i).continuousOn.mono (hK₁s i)),
    image_mono (hWK i),?_,?_⟩,hO,fun _ => inter_subset_left,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (B i).map_source (hK₁s i hx)
  · rintro _ ⟨q,⟨x,hx,rfl⟩,rfl⟩
    change (B i).symm (B i x) ∈ D
    rw [(B i).left_inv (hWs i hx)]
    exact hx.2
  · intro x hx
    have hxCover : x ∈ ⋃ i, (c i).innerSource := hcover.symm ▸ mem_univ x
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxCover
    have hxW : x ∈ W i := ⟨hi,hIn hx⟩
    have hqU : B i x ∈ U i := mem_image_of_mem _ hxW
    have hread : (c i).coordinates.symm (B i x) = x := (B i).left_inv (hWs i hxW)
    have hLevel : closure {x | f x < a} ⊆ {x | f x ≤ a} := by
      apply closure_minimal _ (isClosed_le hf.continuous continuous_const)
      intro y hy
      exact (show f y < a from hy).le
    have hf₀ : f x ≤ a := hLevel hx
    refine ⟨i,B i x,hqU,hread,?_⟩
    apply forcingDomainRegularAt_of_surface_sublevel (c i) (hc i) f hf (a) (U i) (Ω i)
      (hUt i) (hO i) hqU
    · rwa [hread]
    · rw [hread]
      exact hReg x

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fixedForcingWindows
