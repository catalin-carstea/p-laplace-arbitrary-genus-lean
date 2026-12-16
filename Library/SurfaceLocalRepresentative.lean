import SurfaceContinuousSobolevRepresentative
import SurfaceHolderApproximationGeometry
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Filter Function MeasureTheory Set Metric TauCeti
open scoped BoundedContinuousFunction NNReal ENNReal ContDiff Manifold Topology
namespace PLaplaceGenus.DirichletHolder
open RelativelyCompactSurfaceChart
variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := p) (a) hpTop
local notation "E" => ChartPlane

include hc
omit [T2Space M] [Fintype ι] hc in
private theorem local_interiorPoint_iff_pos {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ e.source) :
    (𝓡∂ 2).IsInteriorPoint x ↔ 0 < (e x).val 0 := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx]
  have hr := interior_range_modelWithCornersEuclideanHalfSpace 2
  constructor
  · intro h
    have h' := e.interior_extend_target_subset_interior_range h
    rw [hr] at h'
    exact h'
  · intro h
    apply e.mem_interior_extend_target (e.map_source hx)
    rw [hr]
    exact h

def surfaceInteriorCoordinatePatch (i : ι) (W : Set M) : Set E :=
  (c i).coordinates '' (W ∩ (𝓡∂ 2).interior M)
omit [T2Space M] [Fintype ι] in
theorem surfaceInteriorCoordinatePatch_isOpen (i : ι) {W : Set M} (hW : IsOpen W)
    (hWc : W ⊆ (c i).source) : IsOpen (surfaceInteriorCoordinatePatch c i W) := by
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, ⟨hxW, hxint⟩, rfl⟩
  have hsrc := (c i).source_subset (hWc hxW)
  have hpos := (local_interiorPoint_iff_pos (hc i) hsrc).1 hxint
  have hext : (c i).coordinates x ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpos
  exact (c i).chart.extend_image_nhds_mem_nhds_of_mem_interior_range hsrc hext
    ((hW.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))).mem_nhds ⟨hxW, hxint⟩)
omit [T2Space M] [Fintype ι] in
private theorem patch_domain (i : ι) {W : Set M} (hWc : W ⊆ (c i).source) :
    surfaceInteriorCoordinatePatch c i W ⊆ (c i).domain := by
  rw [← (c i).coordinates_image_source_interior (hc i)]
  exact image_mono fun _ h => ⟨hWc h.1, h.2⟩

omit [Fintype ι] in
theorem localRepresentatives_eq_on_interior
    (u : U) (idx : κ → ι) (W : κ → Set M) (g : κ → M → ℝ)
    (hW : ∀ k, IsOpen (W k)) (hWc : ∀ k, W k ⊆ (c (idx k)).source)
    (hgC : ∀ k, ContinuousOn (g k) (W k))
    (hg : ∀ k, (W1p.value (u.val (idx k)) : E → ℝ) =ᵐ[volume.restrict (surfaceInteriorCoordinatePatch c (idx k) (W k))]
      g k ∘ (c (idx k)).coordinates.symm) :
    ∀ k l x, x ∈ W k → x ∈ W l → x ∈ (𝓡∂ 2).interior M → g k x = g l x := by
  intro k l x hxk hxl hxint
  let i := idx k
  let j := idx l
  let B := surfaceInteriorCoordinatePatch c i (W k ∩ W l)
  let φ := (a).transition i j
  have hOpen : IsOpen B := surfaceInteriorCoordinatePatch_isOpen c hc i ((hW k).inter (hW l))
    (fun _ hx => hWc k hx.1)
  have hB : B ⊆ (a).overlapSource i j := by
    rintro q ⟨y, ⟨⟨hyk, hyl⟩, hyi⟩, rfl⟩
    exact ⟨y, ⟨⟨hWc k hyk, hWc l hyl⟩, hyi⟩, rfl⟩
  have hBi : B ⊆ surfaceInteriorCoordinatePatch c i (W k) := image_mono fun _ h => ⟨h.1.1, h.2⟩
  have hBj : MapsTo φ.toFun B (surfaceInteriorCoordinatePatch c j (W l)) := by
    rintro q ⟨y, ⟨⟨hyk, hyl⟩, hyi⟩, rfl⟩
    have hs : y ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset (hWc k hyk)
    change (c j).coordinates ((c i).coordinates.symm ((c i).coordinates y)) ∈ _
    rw [(c i).coordinates.left_inv hs]
    exact ⟨y, ⟨hyl, hyi⟩, rfl⟩
  have hC1 : ContinuousOn (g k ∘ (c i).coordinates.symm) B := by
    apply (hgC k).comp ((c i).chart.continuousOn_extend_symm.mono ?_) ?_
    · exact hBi.trans ((patch_domain c hc i (hWc k)).trans ((c i).domain_subset_coordinateClosure (hc i)) |>.trans (c i).coordinateClosure_subset_extendedTarget)
    · rintro q ⟨y, ⟨⟨hyk, _⟩, _⟩, rfl⟩
      rw [(c i).coordinates.left_inv (by simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset (hWc k hyk))]
      exact hyk
  have hC2 : ContinuousOn ((g l ∘ (c j).coordinates.symm) ∘ φ.toFun) B := by
    have hh : ContinuousOn (g l ∘ (c j).coordinates.symm) (surfaceInteriorCoordinatePatch c j (W l)) := by
      apply (hgC l).comp ((c j).chart.continuousOn_extend_symm.mono ?_) ?_
      · exact (patch_domain c hc j (hWc l)).trans ((c j).domain_subset_coordinateClosure (hc j)) |>.trans (c j).coordinateClosure_subset_extendedTarget
      · rintro q ⟨y, ⟨hyl, _⟩, rfl⟩
        rw [(c j).coordinates.left_inv (by simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset (hWc l hyl))]
        exact hyl
    exact hh.comp (φ.differentiableOn.continuousOn.mono hB) hBj
  have hAEi := ae_restrict_of_ae_restrict_of_subset hBi (hg k)
  have hAEj0 := (ae_restrict_iff' (surfaceInteriorCoordinatePatch_isOpen c hc j (hW l) (hWc l)).measurableSet).mp (hg l)
  classical
  have hAEj1 : (W1p.value (u.val j) : E → ℝ) =ᵐ[volume.restrict ((a).overlapTarget i j)]
      (fun q => if q ∈ surfaceInteriorCoordinatePatch c j (W l) then (g l ∘ (c j).coordinates.symm) q else W1p.value (u.val j) q) := by
    filter_upwards [ae_restrict_of_ae hAEj0] with q hq
    split_ifs with h
    · exact hq h
    · rfl
  have hAEj := φ.ae_comp hAEj1
  have hU := (a).value_overlap_of_compatible hpTop u.val u.property i j
  have hEq : EqOn (g k ∘ (c i).coordinates.symm) ((g l ∘ (c j).coordinates.symm) ∘ φ.toFun) B := by
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E)) ?_ hOpen hC1 hC2
    filter_upwards [hAEi, ae_restrict_of_ae_restrict_of_subset hB hU,
      ae_restrict_of_ae_restrict_of_subset hB hAEj, ae_restrict_mem hOpen.measurableSet] with q h1 h2 h3 hq
    exact h1.symm.trans (h2.trans (by simpa only [Function.comp_apply, hBj hq, ite_true] using h3))
  have hxB : (c i).coordinates x ∈ B := ⟨x, ⟨⟨hxk, hxl⟩, hxint⟩, rfl⟩
  have hs : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset (hWc k hxk)
  have hs' : x ∈ (c j).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset (hWc l hxl)
  have h := hEq hxB
  change g k ((c i).coordinates.symm ((c i).coordinates x)) =
    g l ((c j).coordinates.symm ((c j).coordinates ((c i).coordinates.symm ((c i).coordinates x)))) at h
  simpa only [(c i).coordinates.left_inv hs, (c j).coordinates.left_inv hs'] using h

omit [Fintype ι] in
theorem exists_continuous_of_localRepresentatives
    (u : U) (idx : κ → ι) (W : κ → Set M) (g : κ → M → ℝ)
    (hW : ∀ k, IsOpen (W k)) (hWc : ∀ k, W k ⊆ (c (idx k)).source)
    (hgC : ∀ k, ContinuousOn (g k) (W k))
    (hg : ∀ k, (W1p.value (u.val (idx k)) : E → ℝ) =ᵐ[volume.restrict (surfaceInteriorCoordinatePatch c (idx k) (W k))]
      g k ∘ (c (idx k)).coordinates.symm)
    (hcover : (⋃ k, W k) = univ) :
    ∃ f : M → ℝ, Continuous f ∧ ∀ k, EqOn f (g k) (W k) := by
  classical
  have hEq : ∀ k l, EqOn (g k) (g l) (W k ∩ W l) := by
    intro k l
    have he : EqOn (g k) (g l) ((W k ∩ W l) ∩ (𝓡∂ 2).interior M) := by
      rintro x ⟨⟨h1, h2⟩, h3⟩
      exact localRepresentatives_eq_on_interior c hc horient hpTop u idx W g hW hWc hgC hg k l x h1 h2 h3
    apply he.of_subset_closure ((hgC k).mono inter_subset_left) ((hgC l).mono inter_subset_right) inter_subset_left
    exact (dense_surfaceInterior (M := M)).open_subset_closure_inter ((hW k).inter (hW l))
  have hmem (x : M) : ∃ k, x ∈ W k := by
    have : x ∈ ⋃ k, W k := by rw [hcover]; trivial
    exact mem_iUnion.mp this
  let pick (x : M) := Classical.choose (hmem x)
  let f (x : M) := g (pick x) x
  have hf (k : κ) : EqOn f (g k) (W k) := by
    intro x hx
    exact hEq (pick x) k ⟨Classical.choose_spec (hmem x), hx⟩
  refine ⟨f, ?_, hf⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  let k := pick x
  have hx : x ∈ W k := Classical.choose_spec (hmem x)
  have he : f =ᶠ[𝓝 x] g k := by
    filter_upwards [(hW k).mem_nhds hx] with y hy
    exact hf k hy
  exact (((hgC k) x hx).continuousAt ((hW k).mem_nhds hx)).congr he.symm

omit [Fintype ι] in
theorem exists_continuous_surface_of_localRepresentatives
    (u : U) (idx : κ → ι) (W : κ → Set M) (g : κ → M → ℝ)
    (hW : ∀ k, IsOpen (W k)) (hWc : ∀ k, W k ⊆ (c (idx k)).source)
    (hgC : ∀ k, ContinuousOn (g k) (W k))
    (hg : ∀ k, (W1p.value (u.val (idx k)) : E → ℝ) =ᵐ[volume.restrict (surfaceInteriorCoordinatePatch c (idx k) (W k))]
      g k ∘ (c (idx k)).coordinates.symm)
    (hcover : (⋃ k, W k) = univ) :
    ∃ f : M → ℝ, Continuous f ∧ (∀ k, EqOn f (g k) (W k)) ∧
      ∀ j, (W1p.value (u.val j) : E → ℝ) =ᵐ[(a).chartMeasure j] f ∘ (c j).coordinates.symm := by
  classical
  obtain ⟨f, hf, hfW⟩ := exists_continuous_of_localRepresentatives c hc horient hpTop u idx W g hW hWc hgC hg hcover
  refine ⟨f, hf, hfW, ?_⟩
  intro j
  let P (k : κ) := surfaceInteriorCoordinatePatch c j (W k ∩ (c j).source)
  have hPopen (k) : IsOpen (P k) := surfaceInteriorCoordinatePatch_isOpen c hc j ((hW k).inter (c j).isOpen_source) inter_subset_right
  have hPdom (k) : P k ⊆ (c j).domain := patch_domain c hc j inter_subset_right
  have hcoverP : (⋃ k, P k) = (c j).domain := by
    apply subset_antisymm
    · exact iUnion_subset hPdom
    · rw [← (c j).coordinates_image_source_interior (hc j)]
      rintro q ⟨x, ⟨hxs, hxi⟩, rfl⟩
      have hx : x ∈ ⋃ k, W k := by rw [hcover]; trivial
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨k, ⟨x, ⟨⟨hxk, hxs⟩, hxi⟩, rfl⟩⟩
  have hlocal (k : κ) : (W1p.value (u.val j) : E → ℝ) =ᵐ[volume.restrict (P k)] f ∘ (c j).coordinates.symm := by
    let i := idx k
    let φ := (a).transition j i
    have hB : P k ⊆ (a).overlapSource j i := by
      rintro q ⟨x, ⟨⟨hxk, hxs⟩, hxi⟩, rfl⟩
      exact ⟨x, ⟨⟨hxs, hWc k hxk⟩, hxi⟩, rfl⟩
    have hmap : MapsTo φ.toFun (P k) (surfaceInteriorCoordinatePatch c i (W k)) := by
      rintro q ⟨x, ⟨⟨hxk, hxs⟩, hxi⟩, rfl⟩
      have hs : x ∈ (c j).coordinates.source := by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hxs
      change (c i).coordinates ((c j).coordinates.symm ((c j).coordinates x)) ∈ _
      rw [(c j).coordinates.left_inv hs]
      exact ⟨x, ⟨hxk, hxi⟩, rfl⟩
    have hAE0 := (ae_restrict_iff' (surfaceInteriorCoordinatePatch_isOpen c hc i (hW k) (hWc k)).measurableSet).mp (hg k)
    have hAE1 : (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict ((a).overlapTarget j i)]
        (fun q => if q ∈ surfaceInteriorCoordinatePatch c i (W k) then (g k ∘ (c i).coordinates.symm) q else W1p.value (u.val i) q) := by
      filter_upwards [ae_restrict_of_ae hAE0] with q hq
      split_ifs with h
      · exact hq h
      · rfl
    have hAE := φ.ae_comp hAE1
    have hU := (a).value_overlap_of_compatible hpTop u.val u.property j i
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB hU,
      ae_restrict_of_ae_restrict_of_subset hB hAE, ae_restrict_mem (hPopen k).measurableSet] with q h1 h2 hq
    have h2' : W1p.value (u.val i) (φ.toFun q) = g k ((c i).coordinates.symm (φ.toFun q)) := by
      simpa only [Function.comp_apply, hmap hq, ite_true] using h2
    obtain ⟨x, ⟨⟨hxk, hxs⟩, hxi⟩, rfl⟩ := hq
    have hs : x ∈ (c j).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hxs
    have hs' : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset (hWc k hxk)
    change W1p.value (u.val j) ((c j).coordinates x) = f ((c j).coordinates.symm ((c j).coordinates x))
    have ht : φ.toFun ((c j).coordinates x) = (c i).coordinates x := by
      change (c i).coordinates ((c j).coordinates.symm ((c j).coordinates x)) = _
      rw [(c j).coordinates.left_inv hs]
    rw [ht, (c i).coordinates.left_inv hs'] at h2'
    rw [ht] at h1
    rw [(c j).coordinates.left_inv hs, hfW k hxk]
    exact h1.trans h2'
  obtain ⟨T, hT, hTunion⟩ := TopologicalSpace.isOpen_iUnion_countable P hPopen
  change ∀ᵐ q ∂volume.restrict ((c j).domain : Set E), _
  rw [← hcoverP, ← hTunion]
  exact (ae_restrict_biUnion_iff P hT _).mpr (fun k _ => hlocal k)

#print axioms localRepresentatives_eq_on_interior
#print axioms exists_continuous_of_localRepresentatives
#print axioms exists_continuous_surface_of_localRepresentatives
end PLaplaceGenus.DirichletHolder
