import GNStarGraphFinal
import GNReadout
import SurfaceSmoothExtension

/-!
# The Gunning–Narasimhan immersion and the conformal readout, without premises

For a compact connected surface `M : Type` with nonempty boundary, `GNImmersionPremise d b J`
holds for every smooth `J` of the double with `J² = -1`
(`GNChain.immersion_proved`, from `P3` and `P5`). Consequently the instantiated conformal
readout `exists_readout_puncturedDouble` (E7, `lem:frame` / `eq:frame`) holds with its premise
discharged: the extended metric of the double is `e^{2λ} κ^*(dx² + dy²)` for a holomorphic
immersion `κ` of the punctured double, with smooth inverse developing vectors (the input of
`PLaplaceGenus.Wolff.contMDiffOn_inverseDevelopingVector`).
-/

open Set Function Topology Bundle
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace

noncomputable section

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

namespace PLaplaceGenus.ComplexAtlas.GNReadout

open PLaplaceGenus.SurfaceDouble SurfaceExtension PLaplaceGenus.ComplexAtlas.GNDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **The Gunning–Narasimhan premise, proved.** -/
theorem gnImmersionPremise_proved (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) : GNImmersionPremise d b J :=
  PLaplaceGenus.GNIntegrate.GNChain.immersion_proved d b J hJ

variable [RiemannianBundle (TangentSpace HS : M → Type _)]
  [IsContMDiffRiemannianBundle HS ∞ EM (TangentSpace HS : M → Type _)]

/-- **E7 with the premise discharged.** The conformal readout of `eq:frame` on the whole
punctured double, for the extended metric `g`, area form `G` and positive rotation `J`. -/
theorem exists_readout_puncturedDouble_proved (d : Data M) (A : AreaFormOn HS M univ)
    (b : Boundary M) :
    ∃ (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _))
      (G : AreaFormOn I₂ (Space d) univ)
      (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
        (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)),
      (∀ x v w, g.inner (front d x) (mfderiv HS I₂ (front d) x v)
          (mfderiv HS I₂ (front d) x w) = ⟪v, w⟫) ∧
      (∀ i z, z ∈ orientationRegion d i →
        SameOrientation (G.form z) ((orientationRegionArea d A i).form z)) ∧
      (∀ z v, J z (J z v) = -v) ∧
      (∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w) ∧
      (∀ z v, v ≠ 0 → 0 < G.form z v (J z v)) ∧
      ∃ (κ : Punctured d b → EM) (lam : Punctured d b → ℝ),
          ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
          (∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
            planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0) ∧
          ContMDiff I₂ 𝓘(ℝ) ∞ lam ∧
          (∀ q v w, g.inner q.val v w =
            Real.exp (2 * lam q) * ⟪mfderiv I₂ I₂ κ q v, mfderiv I₂ I₂ κ q w⟫) ∧
          (∀ q (v : EM), v ≠ 0 →
            lam q = Real.log (g.inner q.val v v / ‖mfderiv I₂ I₂ κ q v‖ ^ 2) / 2) ∧
          (∀ q (v : EM), det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v)) =
            ‖planeDeriv κ q v‖ ^ 2) ∧
          (∀ q (v : EM), v ≠ 0 → 0 < det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v))) ∧
          ∀ a : EM, ContMDiff I₂ (𝓡 2).tangent ∞
            (fun q => (⟨q, invFun (mfderiv I₂ I₂ κ q) a⟩ :
              TangentBundle I₂ (Punctured d b))) := by
  obtain ⟨g, G, J, hg, hG, hsq, hmetric, hpos, hread⟩ := exists_readout_puncturedDouble d A b
  exact ⟨g, G, J, hg, hG, hsq, hmetric, hpos, hread (gnImmersionPremise_proved d b J hsq)⟩

/-- **Non-vacuity of the collar datum.** Every such surface carries collar data
(`SurfaceExtension.nonempty_data`), so the readout above is realised: there is a collar datum
`d` for which the conclusion of `exists_readout_puncturedDouble_proved` holds for every
orientation `A` and every puncture choice `b`. -/
theorem exists_data_readout_puncturedDouble_proved :
    ∃ d : Data M, ∀ (A : AreaFormOn HS M univ) (b : Boundary M),
      ∃ (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _))
        (G : AreaFormOn I₂ (Space d) univ)
        (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
          (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)),
        (∀ i z, z ∈ orientationRegion d i →
          SameOrientation (G.form z) ((orientationRegionArea d A i).form z)) ∧
        (∀ z v, J z (J z v) = -v) ∧ (∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w) ∧
        (∀ z v, v ≠ 0 → 0 < G.form z v (J z v)) ∧
        GNImmersionPremise d b J := by
  obtain ⟨d⟩ := PLaplaceGenus.SurfaceExtension.nonempty_data (M := M)
  refine ⟨d, fun A b => ?_⟩
  obtain ⟨g, G, J, -, hG, hsq, hmetric, hpos, -⟩ := exists_readout_puncturedDouble_proved d A b
  exact ⟨g, G, J, hG, hsq, hmetric, hpos, gnImmersionPremise_proved d b J hsq⟩

end PLaplaceGenus.ComplexAtlas.GNReadout

#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.gnImmersionPremise_proved
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.exists_readout_puncturedDouble_proved
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.exists_data_readout_puncturedDouble_proved
#print axioms PLaplaceGenus.SurfaceExtension.nonempty_data
