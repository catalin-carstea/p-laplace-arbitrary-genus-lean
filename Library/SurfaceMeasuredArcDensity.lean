import SurfaceMeasuredFaceCoordinates
import BoundaryMeasuredFaceMeasure

noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold ENNReal NNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Bd M)]
  [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]

set_option linter.unusedSectionVars false in
omit [T2Space M] [CompactSpace M] in
/-- Transfer the fixed positive arc measure to its actual physical chart
face. The negative derivative of the tangential coordinate fixes the
positive speed appearing in the normal-current read. -/
theorem SurfaceMeasuredFaceCoordinates.exists_arc_density
    {d : RelativelyCompactSurfaceChart M} {r : SurfaceBoundaryRectangle d}
    (A : SurfaceMeasuredFaceCoordinates d r)
    (Q : ℝ → Bd M) (hQ : Continuous Q) {T : Set ℝ} (hT : IsOpen T)
    (hInj : InjOn Q T) (hImage : Q '' T = A.window)
    (invQ : Bd M → ℝ) (hInvQ : ContinuousOn invQ A.window)
    (hInvQM : MapsTo invQ A.window T) (hInvQL : LeftInvOn invQ Q T)
    (s : ℝ → ℝ) (hs : ContinuousOn s T) (hsPos : ∀ t ∈ T, 0 < s t)
    (hD : ∀ t ∈ T, HasDerivAt (A.coordinate ∘ Q) (-s t) t)
    (density : ℝ → ℝ≥0) (hdensity : ContinuousOn density T) (hdensityPos : ∀ t ∈ T, 0 < density t)
    (μ : Measure (Bd M))
    (hμ : Measure.map Q ((volume.restrict T).withDensity (fun t => (density t : ℝ≥0∞))) =
      μ.restrict A.window) :
    ∃ ratio : ℝ → ℝ≥0, Measurable ratio ∧
      ContinuousOn (fun y => (ratio y : ℝ)) r.face ∧
      (∀ y ∈ r.face, 0 < (ratio y : ℝ)) ∧
      AEMeasurable A.read ((volume.restrict r.face).withDensity (fun y => (ratio y : ℝ≥0∞))) ∧
      Measure.map A.read ((volume.restrict r.face).withDensity (fun y => (ratio y : ℝ≥0∞))) =
        μ.restrict A.window ∧
      (∀ t ∈ T, (ratio (A.coordinate (Q t)) : ℝ) = (density t : ℝ) / s t) := by
  classical
  let y := A.coordinate ∘ Q
  have hQmap : MapsTo Q T A.window := fun t ht => hImage ▸ mem_image_of_mem Q ht
  have hyMap : MapsTo y T r.face := A.coordinate_maps.comp hQmap
  have hSame (t : ℝ) (ht : t ∈ T) : A.read (y t) = Q t := A.read_coordinate (hQmap ht)
  have hyInj : InjOn y T := fun t ht u hu htu =>
    hInj ht hu ((hSame t ht).symm.trans ((congrArg A.read htu).trans (hSame u hu)))
  have hyIm : y '' T = r.face := by
    rw [image_comp, hImage]
    exact Subset.antisymm A.coordinate_maps.image_subset
      (fun z hz => ⟨A.read z, A.read_maps hz, A.coordinate_read hz⟩)
  let inv := invQ ∘ A.read
  have hInvMaps : MapsTo inv r.face T := hInvQM.comp A.read_maps
  have hLeft : LeftInvOn inv y T := by
    intro t ht
    exact (congrArg invQ (hSame t ht)).trans (hInvQL ht)
  have hInvC : ContinuousOn inv r.face :=
    hInvQ.comp A.smooth_read.continuousOn A.read_maps
  let ρ : ℝ → ℝ≥0 := fun z => density (inv z) / Real.toNNReal (s (inv z))
  let ratio := r.face.indicator ρ
  have hρ : ContinuousOn ρ r.face := (hdensity.comp hInvC hInvMaps).div
    ((continuous_real_toNNReal.comp_continuousOn hs).comp hInvC hInvMaps)
    (fun z hz => by positivity [hsPos (inv z) (hInvMaps hz)])
  have hRatioC : ContinuousOn ratio r.face := hρ.congr fun z hz => indicator_of_mem hz _
  have hRatioM : Measurable ratio := hρ.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  have hRatioPos (z : ℝ) (hz : z ∈ r.face) : 0 < (ratio z : ℝ) := by
    change 0 < ((r.face.indicator ρ z : ℝ≥0) : ℝ)
    rw [indicator_of_mem hz]
    change 0 < ((density (inv z) / Real.toNNReal (s (inv z)) : ℝ≥0) : ℝ)
    rw [NNReal.coe_div, Real.coe_toNNReal _ (hsPos (inv z) (hInvMaps hz)).le]
    exact div_pos (by exact_mod_cast hdensityPos (inv z) (hInvMaps hz)) (hsPos (inv z) (hInvMaps hz))
  have hrEq (t : ℝ) (ht : t ∈ T) : (ratio (y t) : ℝ) = (density t : ℝ) / s t := by
    change ((r.face.indicator ρ (y t) : ℝ≥0) : ℝ) = _
    rw [indicator_of_mem (hyMap ht)]
    change ((density (inv (y t)) / Real.toNNReal (s (inv (y t))) : ℝ≥0) : ℝ) = _
    rw [hLeft ht, NNReal.coe_div, Real.coe_toNNReal _ (hsPos t ht).le]
  classical
  let readM := r.face.piecewise A.read (fun _ => Classical.choice ‹Nonempty (Bd M)›)
  have hReadM : Measurable readM :=
    A.smooth_read.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  let ν := (volume.restrict r.face).withDensity (fun z => (ratio z : ℝ≥0∞))
  have hReadAE : A.read =ᵐ[ν] readM := by
    apply (ae_withDensity_iff hRatioM.coe_nnreal_ennreal).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with z hz
    intro _
    simp [readM, hz]
  refine ⟨ratio, hRatioM, NNReal.continuous_coe.comp_continuousOn hRatioC, hRatioPos,
    hReadM.aemeasurable.congr hReadAE.symm, ?_, hrEq⟩
  change Measure.map A.read ν = _
  rw [Measure.map_congr hReadAE, ← hμ]
  apply boundaryMeasured_map_faceDensity hT.measurableSet hyIm hyInj
    (fun t ht => (hD t ht).hasDerivWithinAt) hsPos readM Q hReadM hQ.measurable
    (fun t ht => (piecewise_eq_of_mem _ _ _ (hyMap ht)).trans (hSame t ht)) ratio density
  intro t ht
  have h₁ : ENNReal.ofReal (s t) = ((Real.toNNReal (s t) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h₁, ← ENNReal.coe_mul]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (hsPos t ht).le, hrEq t ht]
  field_simp [(hsPos t ht).ne']

#print axioms SurfaceMeasuredFaceCoordinates.exists_arc_density

end PLaplaceGenus
