import WolffGlobalModulatedDeveloping
import WolffInverseSheetExactArea
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- The moving local inverse with the declared window is a sheet of
the actual global modulation and carries its actual developing area. -/
theorem exists_actualRemappedSheet {p : ℝ} (hp : 1 < p) (h : ℝ)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (κ : M → E) (b θ : M → ℝ)
    (i : ι) (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (hSrc : e.source ⊆ (c i).source ∩ (I).interior M)
    (W : Set E) (hW : IsOpen W) (hWe : W ⊆ e.target)
    (B Θ : E → ℝ) (hB : EqOn (b ∘ e.symm) B W) (hΘ : EqOn (θ ∘ e.symm) Θ W)
    (F : E ≃ₜ E) (hF : (F : E → E) = euclideanModulatedAdaptation hp h B Θ)
    (hΦ : ContMDiff I IE ∞ (globalModulatedDeveloping hp h κ b θ))
    (hImm : ∀ x, Injective (mfderiv I IE (globalModulatedDeveloping hp h κ b θ) x)) :
    ∃ g : OpenPartialHomeomorph M E,
      g.source = e.symm '' W ∧ g.target = F '' W ∧
      (g.symm : E → M) = e.symm ∘ F.symm ∧
      EqOn g (globalModulatedDeveloping hp h κ b θ) g.source ∧
      Measure.map g.symm ((volume : Measure E).restrict g.target) =
        (surfaceDevelopingAreaMeasure c (globalModulatedDeveloping hp h κ b θ) ρ).restrict g.source := by
  let ep := (e.symm.restr W).symm
  have hepT : ep.target = W := by
    change (e.symm.restr W).source = W
    rw [e.symm.restr_source' W hW]
    exact inter_eq_right.mpr hWe
  have hepS : ep.source = e.symm '' W := by
    rw [← ep.symm_image_target_eq_source, hepT]
    rfl
  have hepSub : ep.source ⊆ e.source := by
    rw [hepS]
    rintro _ ⟨q,hq,rfl⟩
    exact e.map_target (hWe hq)
  have hep : EqOn ep κ ep.source := fun x hx => he (hepSub hx)
  have hb : EqOn b (B ∘ ep) ep.source := by
    intro x hx
    have hq : e x ∈ W := hepT ▸ ep.map_source hx
    exact (congrArg b (e.left_inv (hepSub hx))).symm.trans (hB hq)
  have hθ : EqOn θ (Θ ∘ ep) ep.source := by
    intro x hx
    have hq : e x ∈ W := hepT ▸ ep.map_source hx
    exact (congrArg θ (e.left_inv (hepSub hx))).symm.trans (hΘ hq)
  let g := ep.transHomeomorph F
  have hgT : g.target = F '' W := by
    change F.symm ⁻¹' ep.target = F '' W
    rw [hepT]
    ext q
    constructor
    · intro hq
      exact ⟨F.symm q,hq,F.apply_symm_apply q⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,F.symm_apply_apply] using hy
  have hg : EqOn g (globalModulatedDeveloping hp h κ b θ) g.source := by
    intro x hx
    change F (ep x) = globalModulatedDeveloping hp h κ b θ x
    rw [hF]
    exact (globalModulatedDeveloping_eq_local hp h κ b θ ep hep B Θ hb hθ hx).symm
  refine ⟨g,hepS,hgT,rfl,hg,?_⟩
  exact map_inverseSheet_eq_developingArea c hc horient _ hΦ hImm ρ hρ i g hg
    (hepSub.trans hSrc)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_actualRemappedSheet
