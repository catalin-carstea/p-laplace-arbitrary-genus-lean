import SurfaceCollarTime
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

noncomputable section

open Bundle Filter Function Set Manifold
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The coordinate field of a smooth section is smooth within the whole
extended chart target, including points on the model boundary. -/
theorem contDiffOn_boundaryChartVectorField {n : ℕ∞ω}
    [IsManifold I 1 M] [IsManifold I (n + 1) M] (a : M) (v : (x : M) → TangentSpace I x) {V : Set M}
    (hv : ContMDiffOn I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) V) :
    ContDiffOn ℝ n (fun z ↦ (trivializationAt E (TangentSpace I) a
      (⟨(extChartAt I a).symm z, v ((extChartAt I a).symm z)⟩ : TangentBundle I M)).2)
      ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' V) := by
  have : IsManifold I n M := IsManifold.of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) a
  let W := (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' V
  let s : M → TangentBundle I M := fun x ↦ ⟨x, v x⟩
  have hsection : ContMDiffOn (modelWithCornersSelf ℝ E) I.tangent n
      (s ∘ (extChartAt I a).symm) W :=
    hv.comp ((contMDiffOn_extChartAt_symm a).mono inter_subset_left) (fun _ hz ↦ hz.2)
  have hmap : MapsTo (s ∘ (extChartAt I a).symm) W e.source := by
    intro z hz
    rw [TangentBundle.trivializationAt_source]
    change (extChartAt I a).symm z ∈ (chartAt H a).source
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz.1
  have hcoord := ((e.contMDiffOn_iff hmap).mp hsection).2
  simpa only [s, e, Function.comp_apply] using hcoord.contDiffOn

/-- The chart equation gives a manifold integral curve on an arbitrary
time set, including a one-sided initial endpoint of the flow. -/
theorem isMIntegralCurveOn_of_within_extChartAt [IsManifold I 1 M]
    (v : (x : M) → TangentSpace I x) (a : M) {f : ℝ → E} {s : Set ℝ}
    (hmem : MapsTo f s (extChartAt I a).target)
    (hderiv : ∀ t ∈ s, HasDerivWithinAt f
      (tangentCoordChange I ((extChartAt I a).symm (f t)) a ((extChartAt I a).symm (f t))
        (v ((extChartAt I a).symm (f t)))) s t) :
    IsMIntegralCurveOn ((extChartAt I a).symm ∘ f) v s := by
  let φ := extChartAt I a
  intro t ht
  have htarget : f t ∈ φ.target := hmem ht
  have hsource : φ.symm (f t) ∈ φ.source := φ.map_target htarget
  have hφ := mdifferentiableWithinAt_extChartAt_symm htarget
  have hd := (hderiv t ht).hasFDerivWithinAt.hasMFDerivWithinAt
  have hc := hφ.hasMFDerivWithinAt.comp t hd (hmem.mono_right (extChartAt_target_subset_range a))
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hsource
  rw [φ.right_inv htarget] at hinv
  have hsource' : φ.symm (f t) ∈ (chartAt H a).source := by
    simpa only [φ, extChartAt_source] using hsource
  have hφd : mfderiv I 𝓘(ℝ, E) φ (φ.symm (f t)) =
      tangentCoordChange I (φ.symm (f t)) a (φ.symm (f t)) := by
    rw [(hasMFDerivAt_extChartAt (I := I) hsource').mfderiv,
      mfderiv_chartAt_eq_tangentCoordChange hsource']
  have h := DFunLike.congr_fun hinv (v (φ.symm (f t)))
  change (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (f t))
      ((mfderiv I 𝓘(ℝ, E) φ (φ.symm (f t))) (v (φ.symm (f t)))) =
        v (φ.symm (f t)) at h
  rw [hφd] at h
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  change (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (f t))
      ((r : ℝ) • (tangentCoordChange I (φ.symm (f t)) a (φ.symm (f t))) (v (φ.symm (f t)))) =
        (r : ℝ) • v (φ.symm (f t))
  exact ((mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (f t)).map_smul r _).trans
    (congrArg (r • ·) h)

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_boundaryChartVectorField
#print axioms PLaplaceGenus.isMIntegralCurveOn_of_within_extChartAt
