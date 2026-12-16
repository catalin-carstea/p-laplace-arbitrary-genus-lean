import WolffLocalDevelopingArea
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

include hc horient hκ hImm hρ in
/-- An immersive developing map has a local inverse sheet around each
interior point, with the actual adapted area as its pushed Lebesgue
measure. The sheet can be taken inside a prescribed open neighborhood. -/
theorem exists_surfaceDeveloping_localSheet
    (j : ι) {x : M} (hx : x ∈ (c j).source) (hxI : x ∈ (𝓡∂ 2).interior M)
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ e : OpenPartialHomeomorph M E, x ∈ e.source ∧ e.source ⊆ U ∧ EqOn e κ e.source ∧
      Measure.map e.symm ((volume : Measure E).restrict e.target) =
        (surfaceDevelopingAreaMeasure c κ ρ).restrict e.source := by
  let C := c j
  let B := referenceInteriorBranch C (hc j)
  let q := C.coordinates x
  let F := κ ∘ C.coordinates.symm
  have hxB : x ∈ B.source := ⟨hx, hxI⟩
  have hq : q ∈ C.domain := B.map_source hxB
  have hF : ContDiffOn ℝ ∞ F C.coordinateClosure :=
    DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => C)
      (fun _ => hc j) hκ ()
  have hFA : ContDiffAt ℝ ∞ F q :=
    ((hF.mono (C.domain_subset_coordinateClosure (hc j))) q hq).contDiffAt (C.domain.isOpen.mem_nhds hq)
  have hdet : (fderiv ℝ F q).det ≠ 0 := by
    have h := surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
      κ hκ hImm C (hc j) (C.domain_subset_coordinateClosure (hc j) hq)
    rw [surfaceDevelopingJacobian_eq_fderiv κ hκ C (hc j) hq, euclideanJacobian,
      LinearMap.det_toMatrix] at h
    exact h
  let L : E ≃L[ℝ] E := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)).toContinuousLinearEquiv
  have hDiff : HasFDerivAt F (L : E →L[ℝ] E) q := by
    have hEq : (L : E →L[ℝ] E) = fderiv ℝ F q := by
      apply ContinuousLinearMap.ext
      intro z
      exact LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hdet) z
    rw [hEq]
    exact (hFA.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hFA.toOpenPartialHomeomorph F hDiff (by simp)
  let W := B.target ∩ B.symm ⁻¹' U
  have hW : IsOpen W := B.isOpen_inter_preimage_symm hU
  let e := e₀.restr W
  have hSrc : e.source = e₀.source ∩ W := e₀.restr_source' W hW
  have hqS : q ∈ e.source := by
    rw [hSrc]
    refine ⟨hFA.mem_toOpenPartialHomeomorph_source hDiff (by simp), hq, ?_⟩
    change B.symm (B x) ∈ U
    rw [B.left_inv hxB]
    exact hxU
  have heD : e.source ⊆ C.domain := by
    rw [hSrc]
    exact inter_subset_right.trans inter_subset_left
  have heF : (e : E → E) = F := rfl
  let S := B.trans e
  have hSS : S.source = C.coordinates.symm '' e.source := by
    ext y
    constructor
    · intro hy
      have hy' : y ∈ B.source ∩ B ⁻¹' e.source := hy
      exact ⟨B y, hy'.2, B.left_inv hy'.1⟩
    · rintro ⟨y, hy, rfl⟩
      change B.symm y ∈ B.source ∩ B ⁻¹' e.source
      refine ⟨B.map_target (heD hy), ?_⟩
      change B (B.symm y) ∈ e.source
      rwa [B.right_inv (heD hy)]
  have hST : S.target = e.target := by
    change (B.trans e).target = e.target
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.mpr fun y hy => heD (e.map_target hy)
  refine ⟨S, ⟨hxB, hqS⟩, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ B.source ∩ B ⁻¹' e.source := hy
    have hyS : B y ∈ e.source := hy'.2
    rw [hSrc] at hyS
    have hyW : B y ∈ W := hyS.2
    have hym : B.symm (B y) ∈ U := hyW.2
    rwa [B.left_inv hy'.1] at hym
  · intro y hy
    have hy' : y ∈ B.source ∩ B ⁻¹' e.source := hy
    change e (B y) = κ y
    rw [heF]
    change κ (B.symm (B y)) = κ y
    rw [B.left_inv hy'.1]
  · rw [hST, hSS]
    change Measure.map (C.coordinates.symm ∘ e.symm) ((volume : Measure E).restrict e.target) = _
    exact map_localDevelopingBranch_eq_adaptedArea c hc horient κ hκ hImm ρ hρ j e heD
      (fun y _ => congrFun heF y)

#print axioms exists_surfaceDeveloping_localSheet
end PLaplaceGenus.Wolff
