import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

noncomputable section

open Set Filter Function Bundle TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "IE" => 𝓘(ℝ, E)

/-- The inverse derivative applied to any constant target vector is a
smooth tangent field on the interior where the developing map is immersive. -/
theorem contMDiffOn_inverseDevelopingVector
    (κ : N → E) (hκ : ContMDiff I IE ∞ κ) {U : Set N}
    (hU : IsOpen U) (hInterior : ∀ x ∈ U, I.IsInteriorPoint x)
    (hImm : ∀ x ∈ U, Injective (mfderiv I IE κ x)) (a : E) :
    ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, invFun (mfderiv I IE κ x) a⟩ : TangentBundle I N)) U := by
  intro x hx
  have hloc := isLocalDiffeomorphAt_of_injective_mfderiv (I := I) (J := IE)
    (hκ.contMDiffOn : ContMDiffOn I IE ∞ κ U) hU hx (hInterior x hx)
    (by simp) (hImm x hx) rfl
  let g := hloc.localInverse
  let F (y : N) : TangentBundle IE E := ⟨κ y,a⟩
  have hF : ContMDiff I (IE).tangent ∞ F := by
    let S (z : E) : TangentBundle IE E := ⟨z,a⟩
    have hS : ContMDiff IE (IE).tangent ∞ S := by
      change ContMDiff IE (IE).tangent ∞
        ((tangentBundleModelSpaceHomeomorph IE).symm ∘ (fun z : E => (z,a) : E → ModelProd E E))
      apply (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IE)).comp
      rw [show (IE).tangent = 𝓘(ℝ, E × E) from modelWithCornersSelf_prod.symm]
      exact (contDiff_id.prodMk contDiff_const).contMDiff
    exact hS.comp hκ
  have hg : ContMDiffAt IE I ∞ g (κ x) := hloc.contMDiffAt_localInverse
  have hTm : ContMDiffAt (IE).tangent I.tangent ∞ (tangentMap IE I g) (F x) :=
    hg.contMDiffAt_tangentMap (by simp)
  have hSmooth : ContMDiffAt I I.tangent ∞ (fun y => tangentMap IE I g (F y)) x :=
    hTm.comp x hF.contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply hSmooth.congr_of_eventuallyEq
  have hs : κ ⁻¹' g.source ∈ 𝓝 x :=
    (g.open_source.preimage hκ.continuous).mem_nhds hloc.localInverse_mem_source
  have ht : g.target ∈ 𝓝 x := g.open_target.mem_nhds hloc.localInverse_mem_target
  filter_upwards [ht,hs,hU.mem_nhds hx] with y hy hky hyU
  have hgy : ContMDiffAt IE I ∞ g (κ y) :=
    hloc.contMDiffOn_localInverse.contMDiffAt (g.open_source.mem_nhds hky)
  have hy₀ : g (κ y) = y := hloc.localInverse_left_inv hy
  have hyEq : g ∘ κ =ᶠ[𝓝 y] id :=
    hloc.localInverse_eqOn_left.eventuallyEq_of_mem (g.open_target.mem_nhds hy)
  have hD (w : E) : mfderiv IE I g (κ y) (mfderiv I IE κ y w) = w := by
    have he := hyEq.mfderiv_eq (I := I) (I' := I)
    rw [mfderiv_comp y (hgy.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp)),
      mfderiv_id] at he
    exact congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I (g (κ y)) => L w) he
  have hK : Injective (mfderiv I IE κ y) := hImm y hyU
  let w := invFun (mfderiv I IE κ y) a
  have hw : mfderiv I IE κ y w = a :=
    rightInverse_invFun (LinearMap.injective_iff_surjective.mp hK) a
  have hEq : mfderiv IE I g (κ y) a = invFun (mfderiv I IE κ y) a := by
    rw [← hw]
    exact (hD w).trans (leftInverse_invFun hK w).symm
  symm
  change (⟨g (κ y),mfderiv IE I g (κ y) a⟩ : TangentBundle I N) = ⟨y,_⟩
  have hPair : ((g (κ y),mfderiv IE I g (κ y) a) : N × E) = (y, invFun (mfderiv I IE κ y) a) :=
    Prod.ext hy₀ hEq
  exact congrArg (fun z : N × E => (⟨z.1,z.2⟩ : TangentBundle I N)) hPair

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contMDiffOn_inverseDevelopingVector
