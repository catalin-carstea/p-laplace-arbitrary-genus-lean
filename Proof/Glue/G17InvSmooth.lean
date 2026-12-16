import Proof.Glue.G17Decompose

/-!
# G17InvSmooth

Smoothness, `mfderiv` chain rule and non-vanishing of differentials between two presentations
with the same maximal atlas.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace PLaplaceGenus.Invariance17
open RelativelyCompactSurfaceChart Transport17
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M ι : Type} [top : TopologicalSpace M] [T2Space M] [Fintype ι] {a b : ChartedSpace H M}
  [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a] [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs

/-! ## Smoothness and derivatives across the two presentations -/

include ha hb in
theorem contMDiff_real_transfer (hMax : Max(a) = Max(b)) {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) {f : M → ℝ}
    (hf : @ContMDiff ℝ _ _ _ _ _ _ HS M top a ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ n f) :
    @ContMDiff ℝ _ _ _ _ _ _ HS M top b ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ n f := by
  have hid := @ContMDiff.of_le _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _ a id n _
    (@contMDiff_surfaceAtlasIdentity M top b a hb ha hMax.symm) hn
  exact @ContMDiff.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b a _ _ _ _ hf hid

include ha hb in
theorem mdifferentiableAt_id (hMax : Max(a) = Max(b)) (x : M) :
    @MDifferentiableAt ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ HS M top b (id : M → M) x :=
  @ContMDiff.mdifferentiableAt ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ HS M top b id x ∞
    (@contMDiff_surfaceAtlasIdentity M top a b ha hb hMax) (by simp)

include ha hb in
theorem mdifferentiableAt_symm_transfer (hMax : Max(a) = Max(b)) {f : H → M} {y : H}
    (hf : @MDifferentiableAt ℝ _ _ _ _ _ _ HS H _ _ _ _ _ _ _ HS M top a f y) :
    @MDifferentiableAt ℝ _ _ _ _ _ _ HS H _ _ _ _ _ _ _ HS M top b f y :=
  @MDifferentiableAt.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ b
    f y id (mdifferentiableAt_id hMax (f y)) hf

include ha hb in
/-- The derivative of the identity from `b` to `a` is invertible. -/
theorem isInvertible_mfderiv_id (hMax : Max(a) = Max(b)) (x : M) :
    (@mfderiv ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a (id : M → M) x).IsInvertible :=
  @Diffeomorph.isInvertible_mfderiv ℝ _ _ _ _ _ _ _ _ _ _ _ HS HS M top b M top a ∞ x
    (@surfaceAtlasIdentity M top b a hb ha hMax.symm) (by simp)

include ha hb in
theorem mfderiv_real_eq (hMax : Max(a) = Max(b)) {U : M → ℝ} (x : M)
    (hU : @MDifferentiableAt ℝ _ _ _ _ _ _ HS M top a ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ U x) :
    @mfderiv ℝ _ _ _ _ _ _ HS M top b ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ U x =
      (@mfderiv ℝ _ _ _ _ _ _ HS M top a ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ U x).comp
        (@mfderiv ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a (id : M → M) x) :=
  @mfderiv_comp _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ id x U hU
    (mdifferentiableAt_id hMax.symm x)

include ha hb in
theorem mfderiv_real_ne_zero (hMax : Max(a) = Max(b)) {U : M → ℝ} (x : M)
    (hU : @MDifferentiableAt ℝ _ _ _ _ _ _ HS M top a ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ U x)
    (h : @mfderiv ℝ _ _ _ _ _ _ HS M top a ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ U x ≠ 0) :
    @mfderiv ℝ _ _ _ _ _ _ HS M top b ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ U x ≠ 0 := by
  rw [mfderiv_real_eq hMax x hU]
  intro h0
  apply h
  obtain ⟨e, he⟩ := isInvertible_mfderiv_id hMax x
  ext v
  have := congrArg (fun L => L (e.symm v)) h0
  simp only [ContinuousLinearMap.comp_apply, ← he, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at this
  simpa using this

include ha hb in
theorem mfderiv_symm_eq (hMax : Max(a) = Max(b)) {f : H → M} {y : H} :
    @mfderiv ℝ _ _ _ _ _ _ HS H _ _ _ _ _ _ _ HS M top a f y =
      (@mfderiv ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a (id : M → M) (f y)).comp
        (@mfderiv ℝ _ _ _ _ _ _ HS H _ _ _ _ _ _ _ HS M top b f y) := by
  by_cases hf : @MDifferentiableAt ℝ _ _ _ _ _ _ HS H _ _ _ _ _ _ _ HS M top b f y
  · exact @mfderiv_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _ a f y id
      (mdifferentiableAt_id hMax.symm (f y)) hf
  · have hf' : ¬ @MDifferentiableAt ℝ _ _ _ _ _ _ HS H _ _ _ _ _ _ _ HS M top a f y := fun h =>
      hf (mdifferentiableAt_symm_transfer hMax h)
    rw [@mfderiv_zero_of_not_mdifferentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a f y hf',
      @mfderiv_zero_of_not_mdifferentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b f y hf]
    ext
    simp


end PLaplaceGenus.Invariance17
