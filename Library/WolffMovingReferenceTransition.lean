import WolffAdaptedTransitionRead
import WolffMovingCoordinateChange
import WolffReferenceDevelopingTransitions

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "axis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The smooth coordinate change and quantitative data required for the
semiclassical H² pullback. -/
structure ScaledH2CoordinateChange (h L m C : ℝ) (U V : Set E) (f : E → E) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  injectiveOn : InjOn f U
  mapsTo : MapsTo f U V
  first : ∀ q ∈ U, ‖fderiv ℝ f q‖ ≤ L
  determinant : ∀ q ∈ U, m ≤ |(fderiv ℝ f q).det|
  components : ∀ i j : Fin 2, ∀ q ∈ U, let a (x : E) := (fderiv ℝ f x (axis j)) i
    |a q| ≤ C ∧ h * ‖∇ a q‖ ≤ C

/-- Both directions of the actual fixed-to-moving coordinate change,
with common H² constants and the exact physical inverse reads. -/
theorem movingReferenceTransition_of_bounds
    {M : Type*} (T : OpenPartialHomeomorph E E) (F : E ≃ₜ E)
    (g r : E → E) (rRef rDev : E → M)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F : E → E))
    (hInv : ContDiff ℝ (⊤ : ℕ∞) (F.symm : E → E))
    {U : Set E} (hU : U ⊆ T.source) (hgEq : EqOn g T U)
    (hrEq : EqOn r T.symm (T '' U)) (hRead : EqOn (rDev ∘ T) rRef U)
    {h L A B m d D : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hgJet : ∀ q ∈ U, m ≤ |(fderiv ℝ g q).det| ∧
      ‖iteratedFDeriv ℝ 1 g q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 g q‖ ≤ L)
    (hrJet : ∀ q ∈ T '' U, m ≤ |(fderiv ℝ r q).det| ∧
      ‖iteratedFDeriv ℝ 1 r q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 r q‖ ≤ L)
    (hFjet : ∀ q ∈ T '' U, d ≤ |(fderiv ℝ (F : E → E) q).det| ∧
      ‖iteratedFDeriv ℝ 1 (F : E → E) q‖ ≤ B ∧
      h * ‖iteratedFDeriv ℝ 2 (F : E → E) q‖ ≤ B)
    (hIjet : ∀ q ∈ F '' (T '' U), D⁻¹ ≤ |(fderiv ℝ (F.symm : E → E) q).det| ∧
      ‖iteratedFDeriv ℝ 1 (F.symm : E → E) q‖ ≤ A ∧
      h * ‖iteratedFDeriv ℝ 2 (F.symm : E → E) q‖ ≤ A) :
    let V := F '' (T '' U)
    let φ : E → E := F ∘ g
    let ψ : E → E := r ∘ F.symm
    ScaledH2CoordinateChange h (B*L) (d*m) (B*L+B*L^2) U V φ ∧
      ScaledH2CoordinateChange h (L*A) (m*D⁻¹) (L*A+L*A^2) V U ψ ∧
      EqOn rRef ((rDev ∘ F.symm) ∘ φ) U ∧
      EqOn (rDev ∘ F.symm) (rRef ∘ ψ) V := by
  intro V φ ψ
  obtain ⟨hφInj,hφMap,hψInj,hψMap,hφRead,hψRead⟩ :=
    adaptedTransition_read T F g r rRef rDev hU hgEq hrEq hRead
  refine ⟨?_,?_,hφRead,hψRead⟩
  · have hEst (q : E) (hq : q ∈ U) := by
      have hq' : g q ∈ T '' U := (hgEq hq).symm ▸ mem_image_of_mem T hq
      obtain ⟨hmg,hg₁,hg₂⟩ := hgJet q hq
      obtain ⟨hdF,hF₁,hF₂⟩ := hFjet (g q) hq'
      exact movingCoordinateChange_scaledH2 g F hg hF hh h₁ hB hg₁ hg₂ hF₁ hF₂ hmg hdF hm
    refine ⟨hF.comp hg,hφInj,hφMap,fun q hq => (hEst q hq).1,
      fun q hq => (hEst q hq).2.1,?_⟩
    intro i j q hq
    obtain ⟨h₁',h₂'⟩ := (hEst q hq).2.2 i j
    exact ⟨h₁'.trans (le_add_of_nonneg_right (mul_nonneg hB (sq_nonneg L))),h₂'⟩
  · have hEst (q : E) (hq : q ∈ V) := by
      have hq' : F.symm q ∈ T '' U := by
        obtain ⟨y,hy,rfl⟩ := hq
        simpa only [F.symm_apply_apply] using hy
      obtain ⟨hmr,hr₁,hr₂⟩ := hrJet (F.symm q) hq'
      obtain ⟨hDF,hF₁,hF₂⟩ := hIjet q hq
      exact movingCoordinateChange_inverse_scaledH2 r F.symm hr hInv hh h₁ hL hr₁ hr₂
        hF₁ hF₂ hmr hDF (inv_nonneg.mpr hD)
    refine ⟨hr.comp hInv,hψInj,hψMap,fun q hq => (hEst q hq).1,
      fun q hq => (hEst q hq).2.1,?_⟩
    intro i j q hq
    obtain ⟨h₁',h₂'⟩ := (hEst q hq).2.2 i j
    exact ⟨h₁'.trans (le_add_of_nonneg_right (mul_nonneg hL (sq_nonneg A))),h₂'⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.movingReferenceTransition_of_bounds
