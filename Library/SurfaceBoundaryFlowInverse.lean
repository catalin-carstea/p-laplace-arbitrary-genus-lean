import SurfaceHalfSpaceRestriction
import LocalDiffeomorphGerm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

noncomputable section

open Filter Set Function Manifold
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

open TauCeti.HalfSpaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))
private abbrev Tangential := EuclideanSpace ℝ (Fin 1)
private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ↥((𝓡∂ 2).boundary M)

private def preferredChartPD {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
    {I : ModelWithCorners ℝ E H'} [IsManifold I ∞ M] (a : M) :
    PartialDiffeomorph I I M H' ∞ :=
  { toPartialEquiv := (chartAt H' a).toPartialEquiv
    open_source := (chartAt H' a).open_source
    open_target := (chartAt H' a).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

theorem surfaceNormalSplit_symm_tangent (z : EuclideanSpace ℝ (Fin 2)) :
    (surfaceNormalSplit.symm z).2 = TauCeti.euclideanHalfSpaceBoundaryProj 1 z := by
  simp [surfaceNormalSplit]

private theorem surfaceNormalSplit_symm_normal (z : EuclideanSpace ℝ (Fin 2)) :
    (surfaceNormalSplit.symm z).1 = z 0 := by
  rw [← surfaceNormalSplit_apply_normal (surfaceNormalSplit.symm z),
    ContinuousLinearEquiv.apply_symm_apply]

private theorem surfaceNormalSplit_collar (z : Tangential × HalfLine) :
    surfaceNormalSplit.symm (HS ((TauCeti.EuclideanHalfSpace.collarDiffeomorph 1
      (k := ∞)) z)) = (z.2.val 0, z.1) := by
  rw [TauCeti.EuclideanHalfSpace.model_collarDiffeomorph]
  apply Prod.ext
  · rw [surfaceNormalSplit_symm_normal]
    exact TauCeti.EuclideanHalfSpace.collarAmbientEquiv_apply_zero 1 z.1 z.2.val
  · rw [surfaceNormalSplit_symm_tangent]
    exact TauCeti.EuclideanHalfSpace.collarAmbientEquiv_symm_apply_fst 1 _ |>.symm.trans
      (congrArg Prod.fst ((TauCeti.EuclideanHalfSpace.collarAmbientEquiv 1).symm_apply_apply _))

/-- Transfer the local inverse from Euclidean time and tangential coordinates
to the actual manifold boundary and half-line. -/
theorem isLocalDiffeomorphAt_surfaceBoundaryFlow
    (a : Bd M) {Φ : M → ℝ → M}
    {e : OpenPartialHomeomorph (ℝ × Tangential) (ℝ × Tangential)}
    (hside : ∀ x ∈ e.source, x ∈ upperHalfSpace Tangential ↔ e x ∈ upperHalfSpace Tangential)
    (hf : ContDiffOn ℝ ∞ e (upperHalfSpace Tangential ∩ e.source))
    (hg : ContDiffOn ℝ ∞ e.symm (upperHalfSpace Tangential ∩ e.target))
    (hbase : surfaceNormalSplit.symm (extChartAt HS (a : M) a) ∈ e.source)
    (hzero : e (surfaceNormalSplit.symm (extChartAt HS (a : M) a)) =
      surfaceNormalSplit.symm (extChartAt HS (a : M) a))
    (hflow : ∀ᶠ q : Bd M × HalfLine in 𝓝 (a, 0),
      Φ q.1 (q.2.val 0) =
        (extChartAt HS (a : M)).symm
          (surfaceNormalSplit (e (q.2.val 0, chartAt Tangential a q.1)))) :
    IsLocalDiffeomorphAt BP HS ∞ (fun q : Bd M × HalfLine ↦ Φ q.1 (q.2.val 0)) (a, 0) := by
  let : IsManifold (𝓡 1) ∞ (Bd M) := TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)
  let idt := (Diffeomorph.refl (𝓡∂ 1) HalfLine ∞).toPartialDiffeomorph
  let C := (preferredChartPD (I := 𝓡 1) a).prod idt
  let Q := (TauCeti.EuclideanHalfSpace.collarDiffeomorph 1 (k := ∞)).toPartialDiffeomorph
  let R := surfaceHalfSpaceRestrict e hside hf hg
  let S := (preferredChartPD (I := HS) (a : M)).symm
  let d := ((C.trans Q).trans R).trans S
  have hchart :
      surfaceNormalSplit.symm (extChartAt HS (a : M) a) = (0, chartAt Tangential a a) := by
    apply Prod.ext
    · rw [surfaceNormalSplit_symm_normal]
      have hz := (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
        (mem_chart_source H (a : M))).mp a.property
      exact hz
    · rw [surfaceNormalSplit_symm_tangent, TauCeti.boundaryChartedSpace_chartAt_apply]
      rfl
  have hC' : (a, (0 : HalfLine)) ∈ C.source := ⟨mem_chart_source _ _, mem_univ _⟩
  have hCQ : (a, (0 : HalfLine)) ∈ (C.trans Q).source := ⟨hC', mem_univ _⟩
  have hcoords (q : Bd M × HalfLine) :
      surfaceNormalSplit.symm (HS ((C.trans Q) q)) =
        (q.2.val 0, chartAt Tangential a q.1) :=
    surfaceNormalSplit_collar _
  have hCQ' : (C.trans Q) (a, 0) ∈ R.source := by
    change surfaceNormalSplit.symm (HS ((C.trans Q) (a, 0))) ∈ e.source
    rw [hcoords]
    simpa only [hchart, TauCeti.EuclideanHalfSpace.val_zero_apply] using hbase
  have hRval (q : Bd M × HalfLine) :
      ((C.trans Q).trans R) q =
        (𝓡∂ 2).symm (surfaceNormalSplit (e (q.2.val 0, chartAt Tangential a q.1))) := by
    change (𝓡∂ 2).symm (surfaceNormalSplit (e (surfaceNormalSplit.symm (HS ((C.trans Q) q))))) = _
    rw [hcoords]
  have hS : ((C.trans Q).trans R) (a, 0) ∈ S.source := by
    rw [hRval]
    change (𝓡∂ 2).symm (surfaceNormalSplit (e (0, chartAt Tangential a a))) ∈
      (chartAt H (a : M)).target
    rw [← hchart, hzero, ContinuousLinearEquiv.apply_symm_apply]
    simpa only [extChartAt_coe, Function.comp_apply, (𝓡∂ 2).left_inv] using
      ((chartAt H (a : M)).map_source (mem_chart_source H (a : M)))
  have hd : (a, (0 : HalfLine)) ∈ d.source := ⟨⟨hCQ, hCQ'⟩, hS⟩
  refine isLocalDiffeomorphAt_congr_germ (d.isLocalDiffeomorphAt BP HS ∞ hd) ?_
  filter_upwards [hflow] with q hq
  rw [hq]
  change (chartAt H (a : M)).symm ((𝓡∂ 2).symm
    (surfaceNormalSplit (e (q.2.val 0, chartAt Tangential a q.1)))) =
    S (((C.trans Q).trans R) q)
  rw [hRval]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.isLocalDiffeomorphAt_surfaceBoundaryFlow
