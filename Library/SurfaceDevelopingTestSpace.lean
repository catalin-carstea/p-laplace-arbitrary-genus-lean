import SurfaceDevelopingDualSmooth

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function Matrix
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Compactly supported smooth functions whose support is contained in the
specified open testing region. -/
def SurfaceCompactSmoothTests (O : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O}
  zero_mem' := by
    refine ⟨contMDiff_const, ?_, ?_⟩
    · change IsCompact (tsupport (0 : M → ℝ))
      rw [tsupport_zero]
      exact isCompact_empty
    · rw [tsupport_zero]
      exact empty_subset _
  add_mem' := by
    rintro f g ⟨hf, hfc, hfs⟩ ⟨hg, hgc, hgs⟩
    exact ⟨hf.add hg, hfc.add hgc, (tsupport_add f g).trans (union_subset hfs hgs)⟩
  smul_mem' := by
    rintro s f ⟨hf, hfc, hfs⟩
    exact ⟨(contMDiff_const (c := s)).mul hf, HasCompactSupport.smul_left (f := fun _ => s) hfc,
      (tsupport_smul_subset_right (fun _ => s) f).trans hfs⟩

theorem surfaceDevelopingDualDerivative_add
    (κ : M → E) (k : Fin 2) {f g : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) :
    surfaceDevelopingDualDerivative κ k (f + g) =
      surfaceDevelopingDualDerivative κ k f + surfaceDevelopingDualDerivative κ k g := by
  funext x
  have hfx := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hgx := ((hg x).mdifferentiableAt (by simp)).hasMFDerivAt
  simp only [surfaceDevelopingDualDerivative, (hfx.add hgx).mfderiv, Pi.add_apply]
  rfl

theorem surfaceDevelopingDualDerivative_const_smul
    (κ : M → E) (k : Fin 2) (s : ℝ) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    surfaceDevelopingDualDerivative κ k (s • f) = s • surfaceDevelopingDualDerivative κ k f := by
  funext x
  have hfx := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  simp only [surfaceDevelopingDualDerivative, (hfx.const_smul s).mfderiv, Pi.smul_apply]
  rfl

theorem surfaceDevelopingDualDerivative_mul
    (κ : M → E) (k : Fin 2) {f g : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) :
    surfaceDevelopingDualDerivative κ k (f * g) =
      f * surfaceDevelopingDualDerivative κ k g + g * surfaceDevelopingDualDerivative κ k f := by
  funext x
  have hfx := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hgx := ((hg x).mdifferentiableAt (by simp)).hasMFDerivAt
  simp only [surfaceDevelopingDualDerivative, (hfx.mul hgx).mfderiv, Pi.add_apply, Pi.mul_apply]
  rfl

/-- Multiplication by a smooth coefficient is an endomorphism of the actual
compact smooth test space. -/
def surfaceSmoothMultiplyTestEnd {O : Set M}
    (a : M → ℝ) (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a) :
    Module.End ℝ (SurfaceCompactSmoothTests O) where
  toFun f := by
    refine ⟨a * f.val, ha.mul f.property.1, f.property.2.1.mul_left, ?_⟩
    exact (tsupport_mul_subset_right (f := a) (g := f.val)).trans f.property.2.2
  map_add' f g := by
    apply Subtype.ext
    exact mul_add a f.val g.val
  map_smul' s f := by
    apply Subtype.ext
    funext x
    exact mul_left_comm (a x) s (f.val x)

variable [T2Space M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A dual frame derivative is an endomorphism of smooth tests supported in
the interior of the surface. -/
def surfaceDevelopingDualTestEnd
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M) (k : Fin 2) :
    Module.End ℝ (SurfaceCompactSmoothTests O) where
  toFun f := by
    let hsub := tsupport_surfaceDevelopingDualDerivative_subset κ k f.val
    refine ⟨surfaceDevelopingDualDerivative κ k f.val,
      contMDiff_surfaceDevelopingDualDerivative_of_tsupport_interior c hc hcover κ hκ hImm
        f.property.1 (f.property.2.2.trans hO) k,
      f.property.2.1.mono' ((subset_tsupport _).trans hsub), hsub.trans f.property.2.2⟩
  map_add' f g := Subtype.ext (surfaceDevelopingDualDerivative_add κ k f.property.1 g.property.1)
  map_smul' s f := Subtype.ext (surfaceDevelopingDualDerivative_const_smul κ k s f.property.1)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceSmoothMultiplyTestEnd
#print axioms PLaplaceGenus.surfaceDevelopingDualTestEnd
