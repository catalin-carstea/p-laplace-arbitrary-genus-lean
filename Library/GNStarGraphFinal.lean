import GNStarGraphP5
import GNStarHomotopy

/-!
# Star graphs over a proper map, VI: P5 and the immersion, unconditionally

`StarHomotopy.starLoopsCapture_of_proper` proves the capture premise `StarLoopsCapture F` for
every continuous, open, proper `F` with finite fibres on a Hausdorff path-connected space. The
punctured double is path connected (connected and locally path connected), so
`GNChain.p5_of_starLoopsCapture` gives P5 with no further hypotheses
(`GNChain.p5_proved`), and `GNP3.immersion_of_P5` gives the immersion
(`GNChain.immersion_proved`).
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension GNNonvanishing ComplexAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **P5 on the compact double, proved.** -/
theorem p5_proved (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) : P5 d b J := by
  have : LocallyPathConnectedSpace (Punctured d b) :=
    ChartedSpace.locallyPathConnectedSpace EM (Punctured d b)
  have : PathConnectedSpace (Punctured d b) :=
    pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact p5_of_starLoopsCapture d b J hJ fun F hF hFo hFp hfin _ =>
    StarHomotopy.starLoopsCapture_of_proper F hF.1.continuous hFo hFp hfin

/-- **The Gunning–Narasimhan immersion, proved.** -/
theorem immersion_proved (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧
      (∀ q, Function.Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  GNP3.immersion_of_P5 d b J hJ (p5_proved d b J hJ)

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_proved
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_proved
