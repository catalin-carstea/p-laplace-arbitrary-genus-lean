import SurfaceAtlasOrientation
import SurfaceAtlasMetric

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓡 2

variable {M : Type*} [top : TopologicalSpace M]
    [a : ChartedSpace H M] [ha : IsManifold HS ∞ M]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs

set_option maxHeartbeats 4200000 in
/-- A positively oriented developing immersion permits positive preferred
charts while retaining the same smooth and oriented surface. -/
theorem exists_orientedPositivePreferredPresentation
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (o : Manifold.Orientation HS M (Fin 2))
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation κ x) :
    ∃ (b : ChartedSpace H M) (hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b),
      Max(a) = Max(b) ∧
      letI := b
      letI := hb
      ∃ l : Manifold.OrientationLift HS M (Fin 2),
        l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ∧
        (∀ α (x : (chartAt H α).source), l.sign α x = 1) ∧
        ContMDiff HS IE ∞ κ ∧
        (∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
          standardDevelopingOrientation κ x) ∧
        let ma : @IsManifold ℝ _ _ _ _ _ _ HS 1 M top a := by
          let _ : ChartedSpace H M := a
          let _ : IsManifold HS ∞ M := ha
          infer_instance
        ∀ x, @Manifold.Orientation.IsOrientationPreservingAt E H M _ _ _ HS top a _
          E H M _ _ _ HS top b _ (Fin 2) _ ma inferInstance o (Manifold.Orientation.mk l) id x := by
  obtain ⟨b,hb,_,hMax,hPreferred⟩ := exists_surfacePositivePreferredAtlas_of_developing κ hκ hImm
  refine ⟨b,hb,hMax.symm,?_⟩
  let _ : ChartedSpace H M := b
  let _ : IsManifold HS ∞ M := hb
  have hκ' : ContMDiff HS IE ∞ κ := by
    exact @ContMDiff.comp ℝ _ E _ _ H _ HS M top E _ _ H _ HS M top E _ _ E _ IE E _
      b a inferInstance id ∞ κ hκ (@contMDiff_surfaceAtlasIdentity M top b a hb ha hMax)
  obtain ⟨l,hl,hSign,hOrd⟩ := exists_surfaceOrientationLift_of_positivePreferred κ hκ' hPreferred
  refine ⟨l,hl,hSign,hκ',hOrd,?_⟩
  intro ma x
  exact @surfaceAtlasIdentity_isOrientationPreservingAt M top a b ha hb hMax.symm
    o (Manifold.Orientation.mk l) κ x (hκo x) (hOrd x)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_orientedPositivePreferredPresentation
