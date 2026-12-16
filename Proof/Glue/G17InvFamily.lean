import Proof.Glue.G17Decompose

/-!
# G17InvFamily

Cross-presentation comparison of the Sobolev chart families: the interiors agree, so the
compatible section spaces of `toSobolevChartFamily` in two presentations with the same maximal
atlas have the same members (`mem_compat_iff`).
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

section Fam

variable {M ι : Type} [TopologicalSpace M]

/-- `toSobolevChartFamily` with the overlap sets as a parameter. -/
def famS (c : ι → RelativelyCompactSurfaceChart M) (O : ι → ι → Set ChartPlane)
    (hO : ∀ i j, IsOpen (O i j)) (hsub : ∀ i j, O i j ⊆ ((c i).domain : Set ChartPlane))
    (himg : ∀ i j, (c i).coordinateChange (c j) '' O i j = O j i)
    (hinj : ∀ i j, InjOn ((c i).coordinateChange (c j)) (O i j))
    (hbd : ∀ i j, DifferentiableOn ℝ ((c i).coordinateChange (c j)) (O i j) ∧
      ∃ B δ : ℝ, 0 < δ ∧ ∀ x ∈ O i j,
        ‖fderiv ℝ ((c i).coordinateChange (c j)) x‖ ≤ B ∧
          δ ≤ (fderiv ℝ ((c i).coordinateChange (c j)) x).det) :
    SobolevChartFamily ι where
  domain i := (c i).domain
  overlapSource i j := ⟨O i j, hO i j⟩
  overlapTarget i j := ⟨O j i, hO j i⟩
  source_le i j := hsub i j
  target_le i j := hsub j i
  transition i j :=
    { toFun := (c i).coordinateChange (c j)
      image_eq := himg i j
      differentiableOn := (hbd i j).1
      injectiveOn := hinj i j
      derivativeBound := (hbd i j).2.choose
      jacobianLower := (hbd i j).2.choose_spec.choose
      derivative_bound := fun x hx => ((hbd i j).2.choose_spec.choose_spec.2 x hx).1
      jacobianLower_pos := (hbd i j).2.choose_spec.choose_spec.1
      jacobian_bound := fun x hx => ((hbd i j).2.choose_spec.choose_spec.2 x hx).2 }

theorem famS_mem_congr (c : ι → RelativelyCompactSurfaceChart M) {O O' : ι → ι → Set ChartPlane}
    (hOO : O = O')
    (hO : ∀ i j, IsOpen (O i j)) (hsub : ∀ i j, O i j ⊆ ((c i).domain : Set ChartPlane))
    (himg : ∀ i j, (c i).coordinateChange (c j) '' O i j = O j i)
    (hinj : ∀ i j, InjOn ((c i).coordinateChange (c j)) (O i j))
    (hbd : ∀ i j, DifferentiableOn ℝ ((c i).coordinateChange (c j)) (O i j) ∧
      ∃ B δ : ℝ, 0 < δ ∧ ∀ x ∈ O i j,
        ‖fderiv ℝ ((c i).coordinateChange (c j)) x‖ ≤ B ∧
          δ ≤ (fderiv ℝ ((c i).coordinateChange (c j)) x).det)
    (hO' : ∀ i j, IsOpen (O' i j)) (hsub' : ∀ i j, O' i j ⊆ ((c i).domain : Set ChartPlane))
    (himg' : ∀ i j, (c i).coordinateChange (c j) '' O' i j = O' j i)
    (hinj' : ∀ i j, InjOn ((c i).coordinateChange (c j)) (O' i j))
    (hbd' : ∀ i j, DifferentiableOn ℝ ((c i).coordinateChange (c j)) (O' i j) ∧
      ∃ B δ : ℝ, 0 < δ ∧ ∀ x ∈ O' i j,
        ‖fderiv ℝ ((c i).coordinateChange (c j)) x‖ ≤ B ∧
          δ ≤ (fderiv ℝ ((c i).coordinateChange (c j)) x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) (u : ∀ i, W1p volume (c i).domain p) :
    u ∈ (famS c O hO hsub himg hinj hbd).compatibleSubmodule hpTop ↔
      u ∈ (famS c O' hO' hsub' himg' hinj' hbd').compatibleSubmodule hpTop := by
  subst hOO
  rfl

end Fam

variable {M ι : Type} [top : TopologicalSpace M] [T2Space M] [Fintype ι] {a b : ChartedSpace H M}
  [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a] [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs

include ha hb in
theorem interior_eq (hMax : Max(a) = Max(b)) :
    (letI := a; (𝓡∂ 2).interior M) = (letI := b; (𝓡∂ 2).interior M) := by
  have h := @boundary_eq_of_surfaceMaximalAtlas_eq M top a b ha hb hMax
  have ea := @ModelWithCorners.compl_boundary ℝ _ _ _ _ _ _ HS M top a
  have eb := @ModelWithCorners.compl_boundary ℝ _ _ _ _ _ _ HS M top b
  rw [← ea, ← eb, h]

theorem overlapInterior_eq
    (hint : (letI := a; (𝓡∂ 2).interior M) = (letI := b; (𝓡∂ 2).interior M))
    (c d : RelativelyCompactSurfaceChart M) :
    (letI := a; c.overlapInterior d) = (letI := b; c.overlapInterior d) := by
  change c.coordinates '' ((c.source ∩ d.source) ∩ (letI := a; (𝓡∂ 2).interior M)) =
    c.coordinates '' ((c.source ∩ d.source) ∩ (letI := b; (𝓡∂ 2).interior M))
  rw [hint]

theorem mem_compat_iff
    (hint : (letI := a; (𝓡∂ 2).interior M) = (letI := b; (𝓡∂ 2).interior M))
    (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (u : ∀ i, W1p volume (c i).domain p) :
    (letI := a; u ∈ (toSobolevChartFamily c hca horient).compatibleSubmodule hpTop) ↔
      (letI := b; u ∈ (toSobolevChartFamily c hcb horient).compatibleSubmodule hpTop) := by
  exact famS_mem_congr c (O := fun i j => letI := a; (c i).overlapInterior (c j))
    (O' := fun i j => letI := b; (c i).overlapInterior (c j))
    (funext fun i => funext fun j => overlapInterior_eq hint (c i) (c j))
    (fun i j => letI := a; (c i).isOpen_overlapInterior (c j) (hca i))
    (fun i j => letI := a; (c i).overlapInterior_subset_domain (c j) (hca i))
    (fun i j => letI := a; (c i).coordinateChange_image_overlapInterior (c j))
    (fun i j => letI := a; ((c i).coordinateChange (c j)).injOn.mono
      ((c i).overlapInterior_subset_changeSource (c j)))
    (fun i j => letI := a; (c i).coordinateChange_bounds (c j) (hca i) (hca j) (horient i j))
    (fun i j => letI := b; (c i).isOpen_overlapInterior (c j) (hcb i))
    (fun i j => letI := b; (c i).overlapInterior_subset_domain (c j) (hcb i))
    (fun i j => letI := b; (c i).coordinateChange_image_overlapInterior (c j))
    (fun i j => letI := b; ((c i).coordinateChange (c j)).injOn.mono
      ((c i).overlapInterior_subset_changeSource (c j)))
    (fun i j => letI := b; (c i).coordinateChange_bounds (c j) (hcb i) (hcb j) (horient i j))
    hpTop u

end PLaplaceGenus.Invariance17
