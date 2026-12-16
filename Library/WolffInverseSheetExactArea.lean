import WolffLocalDevelopingArea
import WolffInverseSheetAreaRestriction

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- Any branch of the actual developing immersion contained in one
reference chart carries Lebesgue measure to the ambient developing area. -/
theorem map_inverseSheet_eq_developingArea
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (i : ι) (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (hSrc : e.source ⊆ (c i).source ∩ (I).interior M) :
    Measure.map e.symm ((volume : Measure E).restrict e.target) =
      (surfaceDevelopingAreaMeasure c κ ρ).restrict e.source := by
  let B := referenceInteriorBranch (c i) (hc i)
  let f := B.symm.trans e
  have hBs : e.source ⊆ B.source := hSrc
  have hfs : f.source = B '' e.source := by
    change (B.symm.trans e).source = _
    rw [OpenPartialHomeomorph.trans_source'']
    change B '' (B.source ∩ e.source) = _
    rw [inter_eq_right.mpr hBs]
  have hft : f.target = e.target := by
    change (B.symm.trans e).target = _
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.mpr fun q hq => hBs (e.map_target hq)
  have hfd : f.source ⊆ (c i).domain := by
    rw [hfs]
    rintro _ ⟨x,hx,rfl⟩
    exact B.map_source (hBs hx)
  have hfe : EqOn f (κ ∘ (c i).coordinates.symm) f.source := by
    intro q hq
    change e (B.symm q) = κ (B.symm q)
    exact he hq.2
  have hBS : (c i).coordinates.symm '' f.source = e.source := by
    rw [hfs]
    change B.symm '' (B '' e.source) = _
    rw [image_image]
    exact (show EqOn (B.symm ∘ B) id e.source from fun x hx => B.left_inv (hBs hx)).image_eq.trans
      (image_id _)
  have hInv : ((c i).coordinates.symm ∘ f.symm) =ᵐ[(volume : Measure E).restrict e.target] e.symm := by
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with q hq
    change B.symm (B (e.symm q)) = e.symm q
    exact B.left_inv (hBs (e.map_target hq))
  rw [← Measure.map_congr hInv, ← hft, ← hBS]
  exact map_localDevelopingBranch_eq_adaptedArea c hc horient κ hκ hImm ρ hρ i f hfd hfe

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.map_inverseSheet_eq_developingArea
