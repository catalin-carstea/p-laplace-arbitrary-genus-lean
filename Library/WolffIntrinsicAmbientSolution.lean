import WolffConformalNeighborhoodCaller
import SurfaceScalarExtensionSmooth
import SurfaceAmbientGradientFloor
import SurfaceConformalDevelopingMetric

noncomputable section

set_option maxHeartbeats 3800000
set_option cleanup.letToHave false

open Bundle Function Matrix Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff Gradient Manifold Matrix

namespace PLaplaceGenus.SurfaceExtension

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)]

/-- A supplied conformal phase gives a smooth solution on an actual
neighborhood with extended coefficients and a positive intrinsic floor
on the original compact surface. -/
theorem Data.exists_intrinsicAmbientConformalSolution
    (d : Data M) {p : ℝ} (hp : 1 < p)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (logFactor : U → ℝ) (hLog : ContMDiff IA IR ∞ logFactor)
    (g : ContMDiffRiemannianMetric HS ∞ E (TangentSpace HS : M → Type _))
    (weight : M → ℝ) (hWeight : ContMDiff HS IR ∞ weight) (hPos : ∀ x, 0 < weight x) :
    let jU (x : M) : U := ⟨d.inclusion x,hU (mem_range_self x)⟩
    let K := κ ∘ jU
    (∀ x (v w : TangentSpace HS x), g.toContinuousRiemannianMetric.inner x v w =
      Real.exp (2 * logFactor (jU x)) * @inner ℝ E _ (mfderiv HS IA K x v) (mfderiv HS IA K x w)) →
    ∃ (gU : ContMDiffRiemannianMetric IA ∞ E (TangentSpace IA : U → Type _)) (σ : U → ℝ),
      ContMDiff IA IR ∞ σ ∧ (∀ y, 0 < σ y) ∧ (∀ x, σ (jU x) = weight x) ∧
      (∀ x (v w : TangentSpace HS x),
        gU.inner (jU x) (mfderiv HS IA jU x v) (mfderiv HS IA jU x w) = g.inner x v w) ∧
      (∀ y (v w : TangentSpace IA y), gU.inner y v w =
        Real.exp (2 * logFactor y) * @inner ℝ E _ (mfderiv IA IA κ y v) (mfderiv IA IA κ y w)) ∧
      ∃ (W : Opens d.Space) (hWU : W ≤ U) (u : W → ℝ) (hW : range d.inclusion ⊆ W),
        ContMDiff IA IR ∞ u ∧ (∀ y, mfderiv IA IR u y ≠ 0) ∧
        (let j (x : M) : W := ⟨d.inclusion x,hW (mem_range_self x)⟩
         letI : RiemannianBundle (TangentSpace HS : M → Type _) := ⟨g.toRiemannianMetric⟩
         ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ ‖mgradient HS (u ∘ j) x‖) ∧
        let l (y : W) : U := ⟨y.val,hWU y.property⟩
        ∀ (O : Opens E) (r : E → W), ContMDiffOn IA IA ∞ r O →
          let P (q : E) := euclideanJacobian (fderiv ℝ (κ ∘ l ∘ r) q)
          (∀ q ∈ O, 0 < (P q).det) →
          let G (q : E) := Real.exp (2 * logFactor (l (r q))) • ((P q)ᵀ * P q)
          ∀ q ∈ O, coordinateDivergence (fun z => WithLp.toLp 2
            (σ (l (r z)) • fluxVector p (G z) (WithLp.ofLp (gradient (u ∘ r) z)))) q = 0 := by
  intro jU K hMetric
  have hjU : ContMDiff HS IA ∞ jU := fun x =>
    ((ContMDiffAt.subtypeVal_comp_iff U jU x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  let gU := surfaceConformalDevelopingMetric κ hκ hImm logFactor hLog
  have hInner := surfaceConformalDevelopingMetric_inner κ hκ hImm logFactor hLog
  have hRead (x : M) (v w : TangentSpace HS x) :
      gU.inner (jU x) (mfderiv HS IA jU x v) (mfderiv HS IA jU x w) = g.inner x v w := by
    rw [hInner]
    rw [← mfderiv_comp_apply x (hκ.mdifferentiableAt (by simp)) (hjU.mdifferentiableAt (by simp)) v,
      ← mfderiv_comp_apply x (hκ.mdifferentiableAt (by simp)) (hjU.mdifferentiableAt (by simp)) w]
    exact (hMetric x v w).symm
  obtain ⟨σExt,hExt,hExtPos,hExtRead⟩ := d.exists_positive_smoothScalarExtension hWeight hPos
  let σ (y : U) := σExt y.val
  have hσ : ContMDiff IA IR ∞ σ := hExt.comp contMDiff_subtype_val
  have hσpos (y : U) : 0 < σ y := hExtPos y.val
  obtain ⟨W,hWU,u,hW,hu,hNZ,hEquation⟩ :=
    d.exists_noncritical_conformalNeighborhood hp U hU κ hκ hImm σ logFactor hσ hσpos hLog
  exact ⟨gU,σ,hσ,hσpos,hExtRead,hRead,hInner,W,hWU,u,hW,hu,hNZ,
    d.exists_intrinsicGradient_floor_of_ambient W hW u hu hNZ g.toContinuousRiemannianMetric,hEquation⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_intrinsicAmbientConformalSolution
