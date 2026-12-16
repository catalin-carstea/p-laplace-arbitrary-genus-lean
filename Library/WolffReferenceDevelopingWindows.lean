import WolffReferenceForcingBuffers
import WolffBufferedDevelopingWindows

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Regular fixed reference windows and their buffers, with matched
unmodulated developing windows on the same physical sheets. -/
structure ReferenceDevelopingWindows
    (c : ι → RelativelyCompactSurfaceChart M) (e : ι → OpenPartialHomeomorph M E)
    (D G : Set M) where
  Ω : ι → Opens E
  A : ι → Opens E
  V : ι → Opens E
  K₀ : ι → Set E
  K₁ : ι → Set E
  A_domain : ∀ i, (A i : Set E) ⊆ (c i).domain
  Ω_def : ∀ i q, q ∈ A i → (q ∈ Ω i ↔ (c i).coordinates.symm q ∈ D)
  Ω_image : ∀ i, (c i).coordinates.symm '' (Ω i : Set E) ⊆ D
  regular : ∀ x ∈ closure D, ∃ i q,
    q ∈ A i ∧ (c i).coordinates.symm q = x ∧ ForcingDomainRegularAt (Ω i) q
  buffers : ∀ i, IsCompact (K₀ i) ∧ IsCompact (K₁ i) ∧
    closure (Ω i : Set E) ⊆ interior (K₀ i) ∧ K₀ i ⊆ V i ∧
    (V i : Set E) ⊆ K₁ i ∧ K₁ i ⊆ (c i).domain ∧ (c i).coordinates.symm '' K₁ i ⊆ G
  transition : ι → OpenPartialHomeomorph E E
  Ωdev : ι → Opens E
  Vdev : ι → Opens E
  L₀ : ι → Set E
  L₁ : ι → Set E
  forward : ∀ i, (transition i : E → E) = e i ∘ (c i).coordinates.symm
  backward : ∀ i, ((transition i).symm : E → E) = (c i).coordinates ∘ (e i).symm
  reference_inverse_maps : ∀ i, MapsTo (c i).coordinates.symm (K₁ i) (e i).source
  transition_source : ∀ i, K₁ i ⊆ (transition i).source
  Ωdev_eq : ∀ i, (Ωdev i : Set E) = transition i '' (Ω i : Set E)
  Vdev_eq : ∀ i, (Vdev i : Set E) = transition i '' (V i : Set E)
  developing_buffers : ∀ i, IsCompact (L₀ i) ∧ IsCompact (L₁ i) ∧
    (Ωdev i : Set E) ⊆ L₀ i ∧ L₀ i ⊆ Vdev i ∧ (Vdev i : Set E) ⊆ L₁ i ∧ L₁ i ⊆ (e i).target
  L₀_eq : ∀ i, L₀ i = transition i '' K₀ i
  L₁_eq : ∀ i, L₁ i = transition i '' K₁ i
  Ωdev_image : ∀ i, (e i).symm '' (Ωdev i : Set E) = (c i).coordinates.symm '' (Ω i : Set E)
  Vdev_image : ∀ i, (e i).symm '' (Vdev i : Set E) = (c i).coordinates.symm '' (V i : Set E)
  cover : D = ⋃ i, (e i).symm '' (Ωdev i : Set E)

/-- Construct the common fixed windows from a regular sublevel and a
larger protected sheet domain. -/
theorem exists_referenceDevelopingWindows
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (e : ι → OpenPartialHomeomorph M E)
    {G D₂ : Set M} (he : ∀ i, (e i).source = (c i).source ∩ G)
    (hOuter : D₂ ⊆ G) (hD₂ : IsOpen D₂) (hC₂ : IsCompact (closure D₂))
    (hI₂ : closure D₂ ⊆ (HS).interior M)
    (f : M → ℝ) (hf : ContMDiff HS IR ∞ f) (a : ℝ)
    (hIn : closure {x | f x < a} ⊆ D₂)
    (hReg : ∀ x, f x = a → mfderiv HS IR f x ≠ 0) :
    Nonempty (ReferenceDevelopingWindows c e {x | f x < a} D₂) := by
  classical
  obtain ⟨Ω,A,V,K₀,K₁,hA,hΩ,hΩimg,hR,hK,hCover'⟩ :=
    exists_referenceForcingBuffers c hc hCover f hf a hD₂ hC₂ hI₂ hIn hReg
  have hKe (i : ι) : MapsTo (c i).coordinates.symm (K₁ i) (e i).source := by
    intro q hq
    rw [he i]
    have hqD : q ∈ (c i).domain := (hK i).2.2.2.2.2.1 hq
    have hPhys : (c i).coordinates.symm q ∈ D₂ := (hK i).2.2.2.2.2.2 ⟨q,hq,rfl⟩
    exact ⟨((referenceInteriorBranch (c i) (hc i)).map_target hqD).1,hOuter hPhys⟩
  have hData (i : ι) := exists_buffered_developingWindows (c i) (hc i) (e i)
    (Ω := Ω i) (V := V i) (K₀ := K₀ i) (K₁ := K₁ i)
    (subset_closure.trans ((hK i).2.2.1.trans interior_subset))
    (hK i).1 (hK i).2.1 (hK i).2.2.2.1 (hK i).2.2.2.2.1
    (hK i).2.2.2.2.2.1 (hKe i)
  choose T Ωdev Vdev L₀ L₁ hT hTi hSrc hL₁t hL₁e hΩeq hVeq hL₀eq hL₁eq
    hL₀ hL₁ hΩL hL₀V hVL₁ hΩread hVread using hData
  exact ⟨{
    Ω := Ω
    A := A
    V := V
    K₀ := K₀
    K₁ := K₁
    A_domain := hA
    Ω_def := hΩ
    Ω_image := hΩimg
    regular := hR
    buffers := hK
    transition := T
    Ωdev := Ωdev
    Vdev := Vdev
    L₀ := L₀
    L₁ := L₁
    forward := hT
    backward := hTi
    reference_inverse_maps := hKe
    transition_source := hSrc
    Ωdev_eq := hΩeq
    Vdev_eq := hVeq
    developing_buffers := fun i => ⟨hL₀ i,hL₁ i,hΩL i,hL₀V i,hVL₁ i,hL₁e i⟩
    L₀_eq := hL₀eq
    L₁_eq := hL₁eq
    Ωdev_image := hΩread
    Vdev_image := hVread
    cover := hCover'.trans (congrArg (fun F : ι → Set M => ⋃ i, F i) (funext hΩread)).symm
  }⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_referenceDevelopingWindows
