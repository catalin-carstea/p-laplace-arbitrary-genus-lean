import GNHolForm
import GNDbarPunctured

/-!
# P3 on the punctured double, without premises

For a compact connected surface `M : Type` with nonempty boundary, the punctured double carries a
nowhere-vanishing holomorphic `1`-form (`P3`): input I1 is `GNDbar.GNChain.dbarFrameSolvable_doubleJ`
and input I2 is `GNHolForm.GNChain.holOneFormZerosCompact_doubleJ`; zero cancellation (input T)
is used through `GNHolForm.GNChain.p3_of_I1`. Consequently the immersion follows from `P5` alone.
-/

open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNP3

open ComplexAtlas SurfaceDouble SurfaceExtension GNIntegrate.GNChain GNNonvanishing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **P3, proved.** -/
theorem p3 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) : P3 d b J :=
  GNHolForm.GNChain.p3_of_I1 d b J hJ (GNDbar.GNChain.dbarFrameSolvable_doubleJ d b J hJ)

/-- **The immersion from `P5` alone.** -/
theorem immersion_of_P5 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h5 : P5 d b J) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧
      (∀ q, Function.Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  immersion_of_P3_P5 d b J hJ (p3 d b J hJ) h5

end PLaplaceGenus.GNIntegrate.GNP3

#print axioms PLaplaceGenus.GNIntegrate.GNP3.p3
#print axioms PLaplaceGenus.GNIntegrate.GNP3.immersion_of_P5
