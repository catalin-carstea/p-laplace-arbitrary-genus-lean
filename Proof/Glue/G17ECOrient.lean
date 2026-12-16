import Proof.Glue.G17ECPremises

/-!
# Endpoint clauses for Theorem 1.7: co-orientation (`CoOrient17`)

Two admissible covering oriented chart families in which one smooth immersion `k` has positive
Jacobian on the chart domains are co-oriented: at interior points the cross transition has
positive Jacobian by the chain rule through `k` and a covering chart of each family; at boundary
points by continuity, since the Jacobian of a chart transition never vanishes.
-/

noncomputable section

open Set Filter Function TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

set_option autoImplicit false

namespace PLaplaceGenus.EndpointClauses17

open RelativelyCompactSurfaceChart Transport17

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IA" => 𝓡 2

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

theorem pos_coord_iff_interior (z : E) : 0 < z 0 ↔ z ∈ interior (range HS) := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- A point of an atlas chart with positive normal coordinate is an interior point. -/
theorem interior_of_pos {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) {z : E}
    (hz : z ∈ (e.extend HS).target) (hz0 : 0 < z 0) :
    (e.extend HS).symm z ∈ e.source ∧ (HS).IsInteriorPoint ((e.extend HS).symm z) := by
  have hsrc : (e.extend HS).symm z ∈ e.source := by
    have := (e.extend HS).map_target hz
    rwa [OpenPartialHomeomorph.extend_source] at this
  refine ⟨hsrc, ?_⟩
  rw [(HS).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hsrc,
    (e.extend HS).right_inv hz]
  rw [OpenPartialHomeomorph.extend_target'] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact e.mem_interior_extend_target hy ((pos_coord_iff_interior _).mp hz0)

/-- An interior point has positive normal coordinate in every atlas chart. -/
theorem pos_of_interior {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) {x : M}
    (hx : x ∈ e.source) (hint : (HS).IsInteriorPoint x) : 0 < (e.extend HS x) 0 := by
  rw [(HS).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx] at hint
  rw [pos_coord_iff_interior]
  exact interior_mono (OpenPartialHomeomorph.extend_target_subset_range e) hint

set_option maxHeartbeats 2000000 in
/-- Chain rule for `k` across a chart transition at an interior point. -/
theorem det_chain {e e' : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) (he' : e' ∈ atlas H M)
    (k : M → E) (hk : ContMDiff HS IA ∞ k) {z : E}
    (hz : z ∈ ((HS).extendCoordChange e e').source) (hz0 : 0 < z 0) :
    (fderiv ℝ (k ∘ (e.extend HS).symm) z).det =
      (fderiv ℝ (k ∘ (e'.extend HS).symm) ((HS).extendCoordChange e e' z)).det *
        (fderivWithin ℝ ((HS).extendCoordChange e e') ((HS).extendCoordChange e e').source z).det := by
  set τ := (HS).extendCoordChange e e' with hτ
  have hmax := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) he
  have hmax' := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) he'
  have hnhds : 𝓝[range HS] z = 𝓝 z :=
    nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.mp ((pos_coord_iff_interior z).mp hz0))
  have hτn : τ.source ∈ 𝓝 z := by
    have h := (HS).extendCoordChange_source_mem_nhdsWithin hz
    rwa [hnhds] at h
  have hDτ : DifferentiableAt ℝ τ z :=
    (((HS).contDiffOn_extendCoordChange hmax hmax' z hz).contDiffAt hτn).differentiableAt
      (by simp)
  -- the point of `M`
  have hzt : z ∈ (e.extend HS).target := hz.1
  obtain ⟨hxe, hint⟩ := interior_of_pos he hzt hz0
  set x := (e.extend HS).symm z with hx
  have hxe' : x ∈ e'.source := by
    have h : (e.extend HS).symm z ∈ (e'.extend HS).source := hz.2
    rw [OpenPartialHomeomorph.extend_source] at h
    exact h
  have hτz : τ z = e'.extend HS x := rfl
  have hint' : τ z ∈ interior (e'.extend HS).target := by
    rw [hτz]
    exact ((HS).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he' hxe').mp hint
  have hG : ContDiffOn ℝ ∞ (k ∘ (e'.extend HS).symm) (e'.extend HS).target := by
    have h := hk.comp_contMDiffOn (contMDiffOn_extend_symm hmax')
    rw [← OpenPartialHomeomorph.extend_target'] at h
    exact h.contDiffOn
  have hDK : DifferentiableAt ℝ (k ∘ (e'.extend HS).symm) (τ z) :=
    ((hG _ (interior_subset hint')).contDiffAt
      (mem_interior_iff_mem_nhds.mp hint')).differentiableAt (by simp)
  have hEq : (k ∘ (e.extend HS).symm) =ᶠ[𝓝 z] (k ∘ (e'.extend HS).symm) ∘ τ := by
    filter_upwards [hτn] with w hw
    have hw' : (e.extend HS).symm w ∈ e'.source := by
      have h := hw.2
      simpa [OpenPartialHomeomorph.extend_source] using h
    simp only [Function.comp_apply]
    change k ((e.extend HS).symm w) = k ((e'.extend HS).symm (e'.extend HS ((e.extend HS).symm w)))
    rw [(e'.extend HS).left_inv (by simpa [OpenPartialHomeomorph.extend_source] using hw')]
  rw [fderivWithin_of_mem_nhds hτn, hEq.fderiv_eq, fderiv_comp z hDK hDτ]
  simp only [ContinuousLinearMap.det]
  exact LinearMap.det_comp _ _

/-- Positivity of `k` at interior points of the whole chart targets of a family. -/
theorem det_pos_target {ι : Type} (a : ι → RelativelyCompactSurfaceChart M)
    (ha : ∀ i, (a i).chart ∈ atlas H M) (hoa : OrientedFamily a)
    (hcov : (⋃ i, (a i).innerSource) = univ) (k : M → E) (hk : ContMDiff HS IA ∞ k)
    (hRef : ∀ i q, q ∈ (a i).domain → 0 < (fderiv ℝ (k ∘ (a i).coordinates.symm) q).det)
    (i : ι) {z : E} (hz : z ∈ (a i).coordinates.target) (hz0 : 0 < z 0) :
    0 < (fderiv ℝ (k ∘ (a i).coordinates.symm) z).det := by
  obtain ⟨hxi, hint⟩ := interior_of_pos (ha i) hz hz0
  set x := (a i).coordinates.symm z
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hcov ▸ mem_univ x : x ∈ ⋃ i, (a i).innerSource)
  have hxm : x ∈ (a m).source := (a m).innerSource_subset_source hm
  have hzs : z ∈ ((a i).coordinateChange (a m)).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨x, ⟨hxi, (a m).source_subset hxm⟩, (a i).coordinates.right_inv hz⟩
  have hdom : (a i).coordinateChange (a m) z ∈ (a m).domain := by
    rw [← SetLike.mem_coe, ← (a m).coordinates_image_source_interior (ha m)]
    exact ⟨x, ⟨hxm, hint⟩, rfl⟩
  rw [det_chain (ha i) (ha m) k hk hzs hz0]
  exact mul_pos (hRef m _ hdom) (hoa i m z hzs)

theorem det_ne_zero_change {e e' : OpenPartialHomeomorph M H} (he : e ∈ atlas H M)
    (he' : e' ∈ atlas H M) {q : E} (hq : q ∈ ((HS).extendCoordChange e e').source) :
    (fderivWithin ℝ ((HS).extendCoordChange e e') ((HS).extendCoordChange e e').source q).det ≠ 0 := by
  obtain ⟨L, hL⟩ := (HS).isInvertible_fderivWithin_extendCoordChange (n := ∞) (by simp)
    (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas he') hq
  rw [← hL]
  exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

set_option maxHeartbeats 4000000 in
/-- **Cross transitions of two such families are orientation preserving.** -/
theorem cross_pos {ι ι' : Type} (a : ι → RelativelyCompactSurfaceChart M)
    (b : ι' → RelativelyCompactSurfaceChart M)
    (ha : ∀ i, (a i).chart ∈ atlas H M) (hb : ∀ i, (b i).chart ∈ atlas H M)
    (hoa : OrientedFamily a) (hob : OrientedFamily b)
    (hcova : (⋃ i, (a i).innerSource) = univ) (hcovb : (⋃ i, (b i).innerSource) = univ)
    (k : M → E) (hk : ContMDiff HS IA ∞ k)
    (hRefa : ∀ i q, q ∈ (a i).domain → 0 < (fderiv ℝ (k ∘ (a i).coordinates.symm) q).det)
    (hRefb : ∀ i q, q ∈ (b i).domain → 0 < (fderiv ℝ (k ∘ (b i).coordinates.symm) q).det)
    (i : ι) (j : ι') (q : E) (hq : q ∈ ((a i).coordinateChange (b j)).source) :
    0 < (fderivWithin ℝ ((a i).coordinateChange (b j))
      ((a i).coordinateChange (b j)).source q).det := by
  set τ := (a i).coordinateChange (b j) with hτ
  set S := τ.source with hS
  set F : E → ℝ := fun z => (fderivWithin ℝ τ S z).det with hF
  have hmaxa := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) (ha i)
  have hmaxb := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) (hb j)
  -- interior points
  have hpos : ∀ z ∈ S, 0 < z 0 → 0 < F z := by
    intro z hz hz0
    have hchain := det_chain (ha i) (hb j) k hk hz hz0
    have h1 := det_pos_target a ha hoa hcova k hk hRefa i hz.1 hz0
    obtain ⟨hxi, hint⟩ := interior_of_pos (ha i) hz.1 hz0
    have hxj : (a i).coordinates.symm z ∈ (b j).chart.source := by
      have h := hz.2
      simpa [OpenPartialHomeomorph.extend_source] using h
    have hτz0 : 0 < (τ z) 0 := pos_of_interior (hb j) hxj hint
    have h2 := det_pos_target b hb hob hcovb k hk hRefb j (τ.map_source hz).1 hτz0
    rw [hchain] at h1
    exact pos_of_mul_pos_right h1 h2.le
  -- continuity and non-vanishing
  have hcont : ContinuousOn F S :=
    (ContinuousLinearMap.continuous_det).comp_continuousOn
      (((HS).contDiffOn_extendCoordChange hmaxa hmaxb).continuousOn_fderivWithin
        (HS).uniqueDiffOn_extendCoordChange_source (by simp))
  have hne : F q ≠ 0 := det_ne_zero_change (ha i) (hb j) hq
  -- approach `q` along the inward normal
  let v : E := EuclideanSpace.single 0 1
  let path : ℝ → E := fun t => q + t • v
  have hpath0 : path 0 = q := by simp [path]
  have hpc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hq0 : 0 ≤ q 0 := by
    have h : q ∈ range HS := (OpenPartialHomeomorph.extend_target_subset_range _) hq.1
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hrange : ∀ t, 0 ≤ t → path t ∈ range HS := by
    intro t ht
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ (q + t • v) 0
    simp [v]
    linarith
  have htend : Tendsto path (𝓝[>] 0) (𝓝[S] q) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := (hpc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hpath0] at h
    · have hN := (HS).extendCoordChange_source_mem_nhdsWithin hq
      have hR : Tendsto path (𝓝[>] 0) (𝓝[range HS] q) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h := (hpc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rwa [hpath0] at h
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact hrange t (le_of_lt ht)
      exact hR hN
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F (path t) := by
    filter_upwards [htend (self_mem_nhdsWithin), self_mem_nhdsWithin] with t hT' ht
    refine hpos (path t) hT' ?_
    change 0 < (q + t • v) 0
    simp [v]
    have : (0 : ℝ) < t := ht
    linarith
  have hlim : Tendsto (F ∘ path) (𝓝[>] 0) (𝓝 (F q)) := (hcont q hq).tendsto.comp htend
  have hge : 0 ≤ F q := ge_of_tendsto hlim (hev.mono fun t ht => ht.le)
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- **`CoOrient17`.** -/
theorem coOrient17 : CoOrient17 := by
  intro M _ _ _ _ ι ι' c c' hc hc' ho ho' hcover hcover' k hk _ hRef hRef'
  rintro (i | i) (j | j) q hq
  · exact ho' i j q hq
  · exact cross_pos c' c hc' hc ho' ho hcover' hcover k hk hRef' hRef i j q hq
  · exact cross_pos c c' hc hc' ho ho' hcover hcover' k hk hRef hRef' i j q hq
  · exact ho i j q hq

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.coOrient17
