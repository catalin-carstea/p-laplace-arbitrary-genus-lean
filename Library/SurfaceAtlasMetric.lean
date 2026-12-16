import SurfaceAtlasIdentity
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M : Type*} [top : TopologicalSpace M]
    {a b : ChartedSpace H M}
    [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a]
    [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs

/-- The smooth metric in a different preferred-chart presentation is
the pullback along the identity diffeomorphism on the surface. -/
def surfaceAtlasMetric (hAtlas : Max(a) = Max(b))
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ E (TangentSpace HS : M → Type _)) :
    letI := b; letI := hb
    ContMDiffRiemannianMetric HS ∞ E (TangentSpace HS : M → Type _) := by
  have ha₁ : @IsManifold ℝ _ _ _ _ _ _ HS 1 M top a := by
    let _ : ChartedSpace H M := a
    let _ : IsManifold HS ∞ M := ha
    infer_instance
  have hb₁ : @IsManifold ℝ _ _ _ _ _ _ HS 1 M top b := by
    let _ : ChartedSpace H M := b
    let _ : IsManifold HS ∞ M := hb
    infer_instance
  have hSmooth : @ContMDiff ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a (∞ + 1) (id : M → M) := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ from by simp]
    exact @contMDiff_surfaceAtlasIdentity M top b a hb ha hAtlas.symm
  let Φ := @surfaceAtlasIdentity M top b a hb ha hAtlas.symm
  have hInj (x : M) :
      Injective (@mfderiv ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a (id : M → M) x) :=
    (@Diffeomorph.isInvertible_mfderiv ℝ _ _ _ _ _ _ _ _ _ _ _ HS HS M top b M top a ∞ x Φ
      (by simp)).injective
  exact @ContMDiffRiemannianMetric.pullback E _ _ H _ HS M top b hb₁
    E _ _ H _ HS M top a ha₁ ∞ _ g id hSmooth hInj

theorem surfaceAtlasMetric_inner (hAtlas : Max(a) = Max(b))
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ E (TangentSpace HS : M → Type _))
    (x : M) (v w : TangentSpace HS x) :
    let D := @mfderiv ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a (id : M → M) x
    (letI := b; letI := hb
     (@surfaceAtlasMetric M top a b ha hb hAtlas g).inner x v w) =
    (letI := a; letI := ha
     g.inner x (D v) (D w)) := by
  rfl

/-- The exact conformal factor and developing function are carried through
the change of preferred charts with the metric. -/
theorem surfaceAtlasMetric_conformal_read (hAtlas : Max(a) = Max(b))
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ E (TangentSpace HS : M → Type _))
    (κ : M → E)
    (hκ : letI := a; ContMDiff HS (𝓡 2) ∞ κ)
    (logFactor : M → ℝ)
    (hG : letI := a; letI := ha
      ∀ x (v w : TangentSpace HS x), g.inner x v w =
        Real.exp (2 * logFactor x) *
          @inner ℝ E _ (mfderiv HS (𝓡 2) κ x v) (mfderiv HS (𝓡 2) κ x w)) :
    letI := b
    letI := hb
    ∀ x (v w : TangentSpace HS x), (@surfaceAtlasMetric M top a b ha hb hAtlas g).inner x v w =
      Real.exp (2 * logFactor x) *
        @inner ℝ E _ (mfderiv HS (𝓡 2) κ x v) (mfderiv HS (𝓡 2) κ x w) := by
  intro x v w
  have hMD := @ContMDiff.mdifferentiableAt ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a
    id x ∞ (@contMDiff_surfaceAtlasIdentity M top b a hb ha hAtlas.symm) (by simp)
  have hκD := @ContMDiff.mdifferentiableAt ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ (𝓡 2) E _ _
    κ x ∞ hκ (by simp)
  have hChain := @mfderiv_comp ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a _ _ _ _ _
    (𝓡 2) E _ _ id x κ hκD hMD
  let oldRead : E →L[ℝ] E := @mfderiv ℝ _ _ _ _ _ _ HS M top a _ _ _ _ _ (𝓡 2) E _ _ κ x
  let newRead : E →L[ℝ] E := @mfderiv ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ (𝓡 2) E _ _ κ x
  let changeRead : E →L[ℝ] E := @mfderiv ℝ _ _ _ _ _ _ HS M top b _ _ _ _ _ HS M top a id x
  have hRead : newRead = oldRead.comp changeRead := hChain
  rw [@surfaceAtlasMetric_inner M top a b ha hb hAtlas g x v w, hG]
  change Real.exp (2 * logFactor x) * @inner ℝ E _ (oldRead (changeRead v)) (oldRead (changeRead w)) =
    Real.exp (2 * logFactor x) * @inner ℝ E _ (newRead v) (newRead w)
  rw [hRead]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceAtlasMetric
#print axioms PLaplaceGenus.surfaceAtlasMetric_inner

#print axioms PLaplaceGenus.surfaceAtlasMetric_conformal_read
