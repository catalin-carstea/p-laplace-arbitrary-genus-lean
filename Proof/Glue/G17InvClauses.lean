import Proof.Glue.G17InvSmooth

/-!
# G17InvClauses

The abstract clauses `Transport17.Clauses` do not depend on the presentation.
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
/-! ## The abstract clauses in the two presentations -/

section ClausesCross

variable {κ : Type} [Fintype κ] (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ)

include ha hb in
theorem clauses_instance (hMax : Max(a) = Max(b)) {V X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (T : V → X) (E : X → ℝ) (bulk : V → ℝ) (Rep : V → (M → ℝ) → Prop)
    (χ : ℤ) :
    (letI := b; letI := hb; Clauses γ dens (CD γ dens T E Rep) (NC T bulk Rep) χ) →
      (letI := a; letI := ha; Clauses γ dens (CD γ dens T E Rep) (NC T bulk Rep) χ) := by
  have hS : ∀ F : M → ℝ, @ContMDiff ℝ _ _ _ _ _ _ HS M top a ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ ∞ F ↔
      @ContMDiff ℝ _ _ _ _ _ _ HS M top b ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ ∞ F := fun F =>
    ⟨contMDiff_real_transfer hMax le_rfl, contMDiff_real_transfer hMax.symm le_rfl⟩
  have h1 : ∀ F : M → ℝ, @ContMDiff ℝ _ _ _ _ _ _ HS M top a ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ 1 F ↔
      @ContMDiff ℝ _ _ _ _ _ _ HS M top b ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ 1 F := fun F =>
    ⟨contMDiff_real_transfer hMax (WithTop.coe_le_coe.mpr le_top),
      contMDiff_real_transfer hMax.symm (WithTop.coe_le_coe.mpr le_top)⟩
  have hCD : ∀ F J, (letI := b; letI := hb; CD γ dens T E Rep F J) ↔
      (letI := a; letI := ha; CD γ dens T E Rep F J) := by
    intro F J
    constructor
    · rintro ⟨h₁, h₂, zF, hz, hK⟩
      exact ⟨h₁, h₂, zF, hz, fun K zK hKs hzK => hK K zK ((hS K).1 hKs) hzK⟩
    · rintro ⟨h₁, h₂, zF, hz, hK⟩
      exact ⟨h₁, h₂, zF, hz, fun K zK hKs hzK => hK K zK ((hS K).2 hKs) hzK⟩
  have hNC : ∀ F, (letI := b; letI := hb; NC T bulk Rep F) ↔
      (letI := a; letI := ha; NC T bulk Rep F) := by
    intro F
    constructor
    · rintro ⟨zF, u, U, h₁, h₂, h₃, h₄, h₅, h₆⟩
      refine ⟨zF, u, U, h₁, h₂, h₃, (h1 U).2 h₄, fun x => ?_, h₆⟩
      exact mfderiv_real_ne_zero hMax.symm x
        (@ContMDiff.mdifferentiableAt _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _ _ U x 1 h₄
          one_ne_zero) (h₅ x)
    · rintro ⟨zF, u, U, h₁, h₂, h₃, h₄, h₅, h₆⟩
      refine ⟨zF, u, U, h₁, h₂, h₃, (h1 U).1 h₄, fun x => ?_, h₆⟩
      exact mfderiv_real_ne_zero hMax x
        (@ContMDiff.mdifferentiableAt _ _ _ _ _ _ _ _ _ _ a _ _ _ _ _ _ _ _ _ U x 1 h₄
          one_ne_zero) (h₅ x)
  intro h
  obtain ⟨c₁, c₂, c₃, c₄⟩ := h
  refine ⟨fun F hF => ?_, ?_, fun F J θ hF hJ hD hθ => ?_, fun F J hF hJ hN => ?_⟩
  · obtain ⟨J, hJ, huniq⟩ := c₁ F ((hS F).1 hF)
    exact ⟨J, (hCD F J).1 hJ, fun J' hJ' => huniq J' ((hCD F J').2 hJ')⟩
  · obtain ⟨F, J, θ, hF, hJ, hD, hθ, hw⟩ := c₂
    exact ⟨F, J, θ, (hS F).2 hF, (hCD F J).1 hJ, hD, hθ, hw⟩
  · obtain ⟨hle, hiff⟩ := c₃ F J θ ((hS F).1 hF) ((hCD F J).2 hJ) hD hθ
    exact ⟨hle, hiff.trans (hNC F)⟩
  · exact c₄ F J ((hS F).1 hF) ((hCD F J).2 hJ) ((hNC F).2 hN)

end ClausesCross
end PLaplaceGenus.Invariance17
