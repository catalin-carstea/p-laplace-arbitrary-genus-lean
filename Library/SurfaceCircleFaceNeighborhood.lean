import SurfaceCircleArcBranch
import SurfaceNoncriticalRectangle

noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Bd M)]

set_option maxHeartbeats 4000000 in
/-- Shrink a real face around the given point so that its physical image
lies wholly in a specified open circle-parameter branch. -/
theorem exists_surfaceCircleFaceNeighborhood
    (d : RelativelyCompactSurfaceChart M) (hd : d.chart ∈ atlas H M)
    (x : Bd M) (hx : x.val ∈ d.innerSource) {W : Set (Bd M)} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (r : SurfaceBoundaryRectangle d) (A : SurfaceMeasuredFaceCoordinates d r),
      x ∈ A.window ∧ A.window ⊆ W := by
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  let U := d.innerSource ∩ O
  have hxO : x.val ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  have hxU : x.val ∈ U := ⟨hx, hxO⟩
  let y := (d.chart x.val).val 1
  have hxS := d.source_subset (d.innerSource_subset_source hx)
  have hyx : surfaceBoundaryModelPoint y = d.chart x.val :=
    surfaceBoundaryModelPoint_tangent ((surfaceBoundaryPoint_iff_chart_zero hd hxS).1 x.property)
  obtain ⟨r, hy, hr, hMap⟩ := SurfaceBoundaryRectangle.exists_face_mem_noncriticalPatch
    (d.isOpen_innerSource.inter hO) (show U ⊆ d.innerSource from inter_subset_left)
    (show surfaceBoundaryModelPoint y ∈ d.chart '' U from ⟨x.val, hxU, hyx.symm⟩)
  obtain ⟨A⟩ := exists_surfaceMeasuredFaceCoordinates d hd r hr
  have hyEq : A.coordinate x = y := by rw [A.coordinate_eq]; rfl
  have hxA : x ∈ A.window := by
    rw [A.window_eq]
    exact ⟨hx, hyEq.symm ▸ hy⟩
  refine ⟨r, A, hxA, ?_⟩
  intro z hz
  let t := A.coordinate z
  have ht : t ∈ r.face := A.coordinate_maps hz
  have hs : (A.read t).val ∈ d.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
      d.source_subset (A.source_read t ht)
  have hre := A.chart_read t ht
  have hEq : d.coordinates.symm (chartProductCoordinates.symm (0,t)) = z.val := by
    rw [← hre, ContinuousLinearEquiv.symm_apply_apply, d.coordinates.left_inv hs,
      A.read_coordinate hz]
  have htpos : (0,t) ∈ r.closedPositive := ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self ht⟩
  have hzU : z.val ∈ U := by
    have h := hMap htpos
    change d.coordinates.symm (chartProductCoordinates.symm (0,t)) ∈ U at h
    rwa [hEq] at h
  rw [← hOW]
  exact hzU.2

/-- The eligible atlas and the chosen circle component parameters produce
one finite face cover, on which real inverse branches of the same
component parameters are available. -/
theorem exists_finite_surfaceCircleFaceCover
    {ι κ : Type*} (d : ι → RelativelyCompactSurfaceChart M)
    (hd : ∀ i, (d i).chart ∈ atlas H M)
    (hdCover : ∀ x : Bd M, ∃ i, x.val ∈ (d i).innerSource)
    (Q : κ → ℝ → Bd M) (hQ : ∀ i, IsLocalHomeomorph (Q i))
    (hQCover : ∀ x, ∃ i t, Q i t = x) :
    ∃ (S : Finset (Bd M)) (chart : S → ι) (circle : S → κ)
      (r : ∀ a, SurfaceBoundaryRectangle (d (chart a)))
      (A : ∀ a, SurfaceMeasuredFaceCoordinates (d (chart a)) (r a))
      (b : S → OpenPartialHomeomorph ℝ (Bd M)) (periodStart : S → ℝ),
      (∀ a, EqOn (Q (circle a)) (b a) (b a).source ∧
        (A a).window ⊆ (b a).target ∧ (b a).source ⊆ Ioc (periodStart a) (periodStart a + 1)) ∧
      (univ : Set (Bd M)) ⊆ ⋃ a, (A a).window := by
  classical
  have hOne (x : Bd M) :
      ∃ (i : ι) (j : κ) (r : SurfaceBoundaryRectangle (d i))
        (A : SurfaceMeasuredFaceCoordinates (d i) r) (b : OpenPartialHomeomorph ℝ (Bd M)) (s : ℝ),
        EqOn (Q j) b b.source ∧ x ∈ A.window ∧ A.window ⊆ b.target ∧
          b.source ⊆ Ioc s (s + 1) := by
    obtain ⟨i, hi⟩ := hdCover x
    obtain ⟨j, t, ht⟩ := hQCover x
    obtain ⟨b₀, hb₀, hEq⟩ := hQ j t
    let s := t - 1/2
    let b := b₀.restr (Ioo s (s + 1))
    have hbs : b.source = b₀.source ∩ Ioo s (s + 1) := b₀.restr_source' _ isOpen_Ioo
    have htB : t ∈ b.source := by
      rw [hbs]
      exact ⟨hb₀, by dsimp [s]; constructor <;> linarith⟩
    have heq : EqOn (Q j) b b.source := fun u _ => congrFun hEq u
    have hxB : x ∈ b.target := by
      rw [← ht, heq htB]
      exact b.map_source htB
    obtain ⟨r, A, hxA, hAb⟩ := exists_surfaceCircleFaceNeighborhood
      (d i) (hd i) x hi b.open_target hxB
    refine ⟨i, j, r, A, b, s, heq, hxA, hAb, ?_⟩
    rw [hbs]
    exact inter_subset_right.trans Ioo_subset_Ioc_self
  choose i j r A b s hEq hMem hAb hPer using hOne
  let : CompactSpace (Bd M) :=
    isCompact_iff_compactSpace.mp (((HS).isClosed_boundary (n := ∞) (by simp)).isCompact)
  have hCov : (univ : Set (Bd M)) ⊆ ⋃ x, (A x).window :=
    fun x _ => mem_iUnion.mpr ⟨x, hMem x⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (A x).window) (fun x => (A x).open_window) hCov
  refine ⟨S, i ∘ Subtype.val, j ∘ Subtype.val, fun a => r a.val, fun a => A a.val,
    b ∘ Subtype.val, s ∘ Subtype.val, fun a => ⟨hEq a.val, hAb a.val, hPer a.val⟩, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨haS, hxa⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a, haS⟩, hxa⟩

#print axioms exists_surfaceCircleFaceNeighborhood
#print axioms exists_finite_surfaceCircleFaceCover

end PLaplaceGenus
