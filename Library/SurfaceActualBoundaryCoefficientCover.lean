import SurfaceBoundaryCoefficientPatch
import SurfaceWeightedMetricSmoothGerm
import SurfaceSobolevAtlas

noncomputable section

open Set Metric TopologicalSpace Bundle
open scoped ContDiff Manifold Matrix.Norms.Elementwise

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M ι κ : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

omit [ChartedSpace H M] [IsManifold HS ∞ M] in
/-- An augmented atlas is oriented if every supplemental chart is a
recentering of an original chart. Coordinate changes depend on the charts,
so the original transition determinant hypotheses apply directly. -/
theorem surface_supplement_orientation
    (c : ι → RelativelyCompactSurfaceChart M)
    (d : κ → RelativelyCompactSurfaceChart M) (k : κ → ι)
    (hd : ∀ j, (d j).chart = (c (k j)).chart)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det) :
    let C := Sum.elim c d
    ∀ i j, ∀ q ∈ ((C i).coordinateChange (C j)).source,
      0 < (fderivWithin ℝ ((C i).coordinateChange (C j))
        ((C i).coordinateChange (C j)).source q).det := by
  let ref := Sum.elim id k
  have hr (i : ι ⊕ κ) : (Sum.elim c d i).chart = (c (ref i)).chart :=
    Sum.rec (fun _ => rfl) hd i
  intro C i j
  simpa only [C, coordinateChange, hr i, hr j] using ho (ref i) (ref j)

/-- Recenter original charts at actual boundary points. The compact
boundary is covered by small patches protected by SPD extensions of the
same weighted smooth intrinsic metric coefficients. -/
theorem exists_actual_boundaryCoefficientCover [CompactSpace M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hcover : (⋃ i, (c i).source) = univ)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    {σ : M → ℝ} (hσ : ContMDiff HS 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x) (p : ℝ) :
    ∃ (s : Finset ((HS).boundary M)) (d : (i : s) → RelativelyCompactSurfaceChart M)
      (k : (i : s) → ι) (O : (i : s) → Opens ChartPlane) (G : (i : s) → ChartPlane → Mat₂),
      (((HS).interior M) ∪ (⋃ i, (d i).boundaryRegularityPatch) = univ) ∧
      ∀ i, (d i).chart = (c (k i)).chart ∧ (d i).center.val 0 = 0 ∧
        closedBall (d i).center.val ((d i).radius / 2) ⊆ O i ∧
        ContDiff ℝ ∞ (G i) ∧ (∀ q ∈ O i, (G i q).PosDef) ∧
        let A (q : ChartPlane) := weightedPChartMatrix p (σ ((d i).coordinates.symm q))
          (intrinsicChartPlaneMetric g.toContinuousRiemannianMetric (d i) q)
        (∀ q ∈ (d i).domain, G i q = A q) ∧ ContDiffOn ℝ ∞ A (d i).domain := by
  classical
  have hx (x : (HS).boundary M) : ∃ i, x.val ∈ (c i).source := by
    apply mem_iUnion.mp
    rw [hcover]
    exact mem_univ _
  choose j hj using hx
  let e (x : (HS).boundary M) := (c (j x)).chart
  have he (x : (HS).boundary M) : e x ∈ atlas H M := hc (j x)
  have hxe (x : (HS).boundary M) : x.val ∈ (e x).source := (c (j x)).source_subset (hj x)
  choose U A hU hAU hA hApos hAread using fun x =>
    exists_actual_weightedMetric_smoothGerm g hσ hσpos p (e x) (he x) (hxe x)
  obtain ⟨s, d, O, G, hdCover, hd⟩ :=
    exists_finite_boundaryRegularityPatches_with_spd_extensions e he hxe A U hU hAU hA hApos
  refine ⟨s, d, fun i => j i.val, O, G, hdCover, ?_⟩
  intro i
  obtain ⟨heq, _, hz, hCO, hG, hGpos, hGread, hAc⟩ := hd i
  refine ⟨heq, hz, hCO, hG, hGpos, ?_⟩
  exact hAread i.val (d i) heq ▸ ⟨hGread, hAc⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surface_supplement_orientation
#print axioms PLaplaceGenus.exists_actual_boundaryCoefficientCover
