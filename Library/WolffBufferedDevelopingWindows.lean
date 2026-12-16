import WolffBufferedReferenceWindow
import WolffCoordinateRestrictedSheet
import WolffSurfaceDevelopingLocalSheet

noncomputable section

open Function Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Transport two nested open reference windows and their compact
buffers to the same developing sheet. -/
theorem exists_buffered_developingWindows
    (C : RelativelyCompactSurfaceChart M) (hc : C.chart ∈ atlas H M)
    (e : OpenPartialHomeomorph M E)
    {Ω V : Opens E} {K₀ K₁ : Set E}
    (hΩ : (Ω : Set E) ⊆ K₀) (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (h₀V : K₀ ⊆ V) (hV₁ : (V : Set E) ⊆ K₁) (h₁D : K₁ ⊆ C.domain)
    (h₁e : MapsTo C.coordinates.symm K₁ e.source) :
    ∃ (T : OpenPartialHomeomorph E E) (Ω' V' : Opens E) (L₀ L₁ : Set E),
      (T : E → E) = e ∘ C.coordinates.symm ∧
      (T.symm : E → E) = C.coordinates ∘ e.symm ∧
      K₁ ⊆ T.source ∧ L₁ ⊆ T.target ∧ L₁ ⊆ e.target ∧
      (Ω' : Set E) = T '' (Ω : Set E) ∧ (V' : Set E) = T '' (V : Set E) ∧
      L₀ = T '' K₀ ∧ L₁ = T '' K₁ ∧
      IsCompact L₀ ∧ IsCompact L₁ ∧
      (Ω' : Set E) ⊆ L₀ ∧ L₀ ⊆ V' ∧ (V' : Set E) ⊆ L₁ ∧
      e.symm '' (Ω' : Set E) = C.coordinates.symm '' (Ω : Set E) ∧
      e.symm '' (V' : Set E) = C.coordinates.symm '' (V : Set E) := by
  let B := referenceInteriorBranch C hc
  let T := B.symm.trans e
  have hKT : K₁ ⊆ T.source := fun q hq => ⟨h₁D hq,h₁e hq⟩
  have hVT := hV₁.trans hKT
  have hΩT := hΩ.trans (h₀V.trans hVT)
  let Ω' : Opens E := ⟨T '' (Ω : Set E),T.isOpen_image_of_subset_source Ω.isOpen hΩT⟩
  let V' : Opens E := ⟨T '' (V : Set E),T.isOpen_image_of_subset_source V.isOpen hVT⟩
  have hPhysical (A : Set E) (hA : A ⊆ T.source) :
      e.symm '' (T '' A) = C.coordinates.symm '' A := by
    rw [image_image]
    exact (show EqOn (e.symm ∘ T) C.coordinates.symm A from fun q hq =>
      e.left_inv (hA hq).2).image_eq
  refine ⟨T,Ω',V',T '' K₀,T '' K₁,rfl,rfl,hKT,?_,?_,rfl,rfl,rfl,rfl,
    hK₀.image_of_continuousOn (T.continuousOn.mono (h₀V.trans hVT)),
    hK₁.image_of_continuousOn (T.continuousOn.mono hKT),image_mono hΩ,
    image_mono h₀V,image_mono hV₁,hPhysical _ hΩT,hPhysical _ hVT⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact T.map_source (hKT hq)
  · rintro _ ⟨q,hq,rfl⟩
    exact e.map_source (h₁e hq)

/-- An expanded compact core contains the small discs used for the
remainder estimates and retains half of the original interior margin. -/
theorem exists_expanded_developingCore {K U : Set E} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (hMargin : ∀ q ∈ K, closedBall q δ ⊆ U) :
    ∃ K' : Set E, IsCompact K' ∧
      (∀ q ∈ K, closedBall q (δ/2) ⊆ K') ∧
      ∀ q ∈ K', closedBall q (δ/2) ⊆ U := by
  refine ⟨cthickening (δ/2) K,hK.cthickening,
    fun q hq => closedBall_subset_cthickening hq _,?_⟩
  intro q hq
  refine (closedBall_subset_cthickening hq _).trans ?_
  have hHalf := (half_pos hδ).le
  have hThick := cthickening_cthickening_subset hHalf hHalf K
  rw [add_halves] at hThick
  refine hThick.trans ?_
  rw [hK.cthickening_eq_biUnion_closedBall hδ.le]
  exact iUnion₂_subset hMargin

variable {ι : Type*} [Fintype ι] [Nonempty M] [MeasurableSpace M] [BorelSpace M]

/-- Choose one whole sheet per reference chart on its intersection
with the larger interior domain. -/
theorem exists_largerDomain_developingSheets
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (hInj : ∀ i, InjOn κ (c i).source)
    (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {D : Set M} (hD : IsOpen D) (hDI : D ⊆ (I).interior M) :
    ∃ e : ι → OpenPartialHomeomorph M E, ∀ i,
      (e i).source = (c i).source ∩ D ∧ ((e i : OpenPartialHomeomorph M E) : M → E) = κ ∧
      (e i).target = κ '' ((c i).source ∩ D) := by
  have hSheet (i : ι) := exists_coordinateRestrictedSheet κ hκ.continuous
    ((c i).isOpen_source.inter hD) ((hInj i).mono inter_subset_left) (by
      intro x hx
      obtain ⟨e,hex,_,heq,_⟩ := exists_surfaceDeveloping_localSheet c hc horient κ hκ hImm ρ hρ
        i hx.1 (hDI hx.2) hD hx.2
      exact ⟨e,hex,heq⟩)
  exact Classical.skolem.mp hSheet

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_buffered_developingWindows
#print axioms PLaplaceGenus.Wolff.exists_largerDomain_developingSheets

#print axioms PLaplaceGenus.Wolff.exists_expanded_developingCore
