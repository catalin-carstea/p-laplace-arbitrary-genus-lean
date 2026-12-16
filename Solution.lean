import TheoremA1Inverse
import ReconstructionNoncriticalProved
import ReconstructionEffective
import QuadraticDNBridge
import SurfaceMixedRecovery
import MixedGaugeConverse
import SurfaceBulkProperties
import CoordinatePiola
import FluxFrechet
import Topology.SurfaceCapNativeGenus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Proof.Geometry
import Proof.Glue.Glue11
import Proof.Glue.Final11
import Proof.Glue.Final12
import Proof.Glue.Final13
import Proof.Glue.FixedAssembly
import Proof.Glue.Immersion16
import Proof.Glue.G17Complete
import Proof.Glue.Final115
import Proof.Glue.Form122

/-!
# Reference statements: inverse problem for the p-Laplacian on bordered surfaces

Commissioned results of `inbox/p_Laplace_arbitrary_genus.tex`
(SHA-256 0b3166fc05625194901294a08c89598b3a020382d481d7294471b39fe30e84b5):
Theorems 1.1, 1.2, 1.3, 1.4, 1.6, 1.7, 11.5, 12.2 and A.1.

## Shared conventions (TeX lines 113–150, 436–475)

* `M : Type` is a compact connected Hausdorff smooth surface with boundary, modelled on the closed
  half-plane `EuclideanHalfSpace 2` with model `𝓡∂ 2`.  Its boundary `(𝓡∂ 2).boundary M` is
  assumed nonempty where the TeX assumes it.
* Smooth metrics are Mathlib `ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace …)`,
  smooth up to the boundary.  Weights are `ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞` and strictly positive.
* The exponent is `p : ℝ≥0∞` with `1 < p`, `p ≠ ⊤` (that is `1 < p < ∞`) for the boundary maps,
  and `p : ℝ` with `1 < p` where only the real exponent enters.
* **Representation data.**  The Sobolev spaces, the trace space `X_p = W^{1-1/p,p}(∂M)` and the
  reduced energy are built by the checked development on a finite chart family
  `c : ι → RelativelyCompactSurfaceChart M` together with a smooth partition of unity `ρ`
  subordinate to it.  Every statement is universally quantified over every *admissible* family:
  atlas charts (`hc`) with positive transition Jacobians (`horient`, this fixes the orientation
  of `M`), whose half-radius sources cover `M` (`hcover`), with one chart centred on the
  boundary (`hroot`).  Boundary maps are compared for every subordinate partition.  The
  conclusions do not mention `c` or `ρ` except through the orientation in Theorem 1.1, so each
  statement asserts in particular that its content is independent of these choices.
* `Λ_{p,σ,g}` is represented by the Fréchet derivative of the reduced energy
  `surfaceReducedEnergy` on `BoundaryTraceSpace`: the checked `surfaceReducedEnergy_spec` shows
  this derivative exists (strictly) and is the weak current pairing of `eq:DN` with any lift.
  `SameSurfacePDN` is equality of these derivatives for every subordinate partition.
-/


-- The proof imports bring these instances into scope; the reference environment lacks them.
-- Erase them here so that the statements below elaborate exactly as in `Reference.lean`.
attribute [-instance] TopCat.of.chartedSpace

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-! ## Theorem A.1 (`th:HS`, TeX lines 3900–3906) -/

/-- **Theorem A.1.**  For smooth positive symmetric conductivity densities `C₁, C₂` (sections
of `Sym²(TM) ⊗ |Λ²T*M|`, read in the charts of `c` and smooth up to the closed chart cores), the
weak linear Dirichlet-to-Neumann maps of `eq:linDN` on `H^{1/2}(∂M)` coincide if and only if a
smooth diffeomorphism fixing `∂M` pointwise pulls `C₂` back to `C₁`; `PullbackEq` includes the
positivity of the chart Jacobian determinant (orientation preservation). -/
theorem theorem_A_1
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c) :
    SameWeakLinearDN hc horient C₁ C₂ ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ := by
  exact Glue.theorem_A_1 c hc horient hcover root hroot hbd C₁ C₂ h₁ h₂

/-! ## Theorem 1.1 (`th:main`, TeX lines 239–251) -/

/-- **Theorem 1.1.**  For smooth metrics `g₁, g₂` on `M` and `p ∈ (1, ∞) \ {2}`, the unweighted
nonlinear Dirichlet-to-Neumann maps agree if and only if there is an orientation-preserving
smooth diffeomorphism `Φ : M → M` with `Φ|∂M = id` and `Φ^* g₂ = g₁`. -/
theorem theorem_1_1
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)) :
    SameSurfacePDN hc horient hp hpTop
        (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) (fun _ => 1)
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) (fun _ => 1) ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        SurfaceOrientationPreserving c Φ ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            g₁.inner x v w := by
  exact Glue.theorem_1_1 c hc horient hcover root hroot hbd hp hpTop hp₂ g₁ g₂

/-! ## Theorem 1.2 (`th:exist`, TeX lines 259–269) -/

/-- **Theorem 1.2.**  For every `1 < p < ∞`, smooth metric `g` and smooth positive weight `σ`
there are a larger smooth surface `N` without boundary, a smooth embedding `j : M → N`, an open
neighbourhood `U` of `j(M)`, smooth extensions `G, S` of `g, σ` to `U` (with `S > 0`) and a
smooth real `u` on `U` with nowhere vanishing differential which solves
`div_G (S |du|_G^{p-2} ∇_G u) = 0` classically in every chart of `U` (the divergence form
`∂_k (S √det G |du|^{p-2} G^{kl} ∂_l u) = 0`), and `inf_M |d(u ∘ j)|_g > 0`. -/
theorem theorem_1_2
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ} (hp : 1 < p)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace SurfacePlane N)
      (_ : IsManifold (𝓡 2) ∞ N) (j : M → N),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j ∧ Topology.IsEmbedding j ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) j x)) ∧
      ∃ (U : Opens N) (hU : range j ⊆ U)
        (G : ContMDiffRiemannianMetric (𝓡 2) ∞ SurfacePlane (TangentSpace (𝓡 2) : U → Type))
        (S u : U → ℝ),
        let jU : M → U := fun x => ⟨j x, hU (mem_range_self x)⟩
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ S ∧ (∀ y, 0 < S y) ∧ (∀ x, S (jU x) = σ x) ∧
        (∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          G.inner (jU x) (mfderiv (𝓡∂ 2) (𝓡 2) jU x v) (mfderiv (𝓡∂ 2) (𝓡 2) jU x w) =
            g.inner x v w) ∧
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ y, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u y ≠ 0) ∧
        (∀ e ∈ atlas SurfacePlane U, ∀ z ∈ e.target,
          let Gz : SurfacePlane → Matrix (Fin 2) (Fin 2) ℝ := fun w => Matrix.of fun k l =>
            G.inner (e.symm w)
              (mfderiv (𝓡 2) (𝓡 2) e.symm w (EuclideanSpace.single k 1))
              (mfderiv (𝓡 2) (𝓡 2) e.symm w (EuclideanSpace.single l 1))
          coordinateDivergence (fun w => WithLp.toLp 2
            (S (e.symm w) • fluxVector p (Gz w) (WithLp.ofLp (gradient (u ∘ e.symm) w)))) z = 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : M, ∃ v : TangentSpace (𝓡∂ 2) x,
          g.inner x v v ≤ 1 ∧ ε ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (u ∘ jU) x v := by
  exact Glue.theorem_1_2 c hc horient hcover hbd hp g σ hσ hσpos

/-! ## Theorem 1.3 (`th:weight`, TeX lines 280–288) -/

/-- **Theorem 1.3.**  (i) For `p ≠ 2`, the weighted maps `Λ_{p,σ₁,g₁}` and `Λ_{p,σ₂,g₂}` agree if
and only if a smooth diffeomorphism fixing `∂M` pointwise pulls `σ₂^{2/(2-p)} g₂` back to
`σ₁^{2/(2-p)} g₁`.  (ii) If `g₁ = g₂`, equality of the weighted maps forces `σ₁ = σ₂`, for every
`1 < p < ∞` including `p = 2`. -/
theorem theorem_1_3
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    (p ≠ 2 →
      (SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ ↔
        ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
          ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
            σ₂ (Φ x) ^ (2 / (2 - p.toReal)) *
                g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
              σ₁ x ^ (2 / (2 - p.toReal)) * g₁.inner x v w)) ∧
    (g₁ = g₂ →
      SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ →
        σ₁ = σ₂) := by
  exact Glue.theorem_1_3 c hc horient hcover root hroot hbd hp hpTop g₁ g₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos

/-! ## Theorem 1.4 (`th:fixed`, TeX lines 294–309) -/

/-- **Theorem 1.4.**  Fix the finite atlas `c` defining the norms, a smooth immersion
`κ : M → ℝ²`, a constant positive definite `G₀`, `a ≠ 0`, `0 < α < 1` and a compact interval
`[p₀, p₁] ⊂ (1, ∞)`.  Let `g₀ = κ^* G₀` (characterised by `hg₀`), `ℓ = a · κ` and
`s₀ = (aᵀ G₀⁻¹ a)^{1/2}`.  There are `ε, C > 0` such that for every `p ∈ [p₀, p₁]` and every
`C¹` metric `g` with `‖g - g₀‖_{C^{1,α}} < ε`, the variational solution `u` of `eq:dir` with
trace `ℓ|∂M` has a `C²` representative `U` with `‖U - ℓ‖_{C^{2,α}} ≤ C ‖g - g₀‖_{C^{1,α}}` and
`|dU|_{g₀} ≥ s₀ / 2` everywhere on `M`.  Since the chart coefficients of a `C¹` metric have
genuine first derivatives, the finite `C^{1,α}` distance `δ < ε` makes `g` a `C^{1,α}` metric, as
in the TeX; for merely continuous metrics `holderNormWithin` would read junk zero derivatives. -/
theorem theorem_1_4
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (κ : M → SurfacePlane) (hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ)
    (hκimm : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) κ x))
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (hG₀ : G₀.PosDef) (a : Fin 2 → ℝ) (ha : a ≠ 0)
    (g₀ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (hg₀ : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x), g₀.inner x v w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x v) ⬝ᵥ
        G₀ *ᵥ WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x w))
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) {p₀ p₁ : ℝ} (hp₀ : 1 < p₀) (hp₀₁ : p₀ ≤ p₁) :
    let ℓ : M → ℝ := fun x => a ⬝ᵥ WithLp.ofLp (κ x)
    let s₀ : ℝ := Real.sqrt (a ⬝ᵥ G₀⁻¹ *ᵥ a)
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (p : ℝ) (hpI : p ∈ Set.Icc p₀ p₁)
        (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)),
        let δ := atlasMetricHolderDist c 1 α
          (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric).coeff
          (SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric).coeff
        δ < ENNReal.ofReal ε →
        ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
          (hρ : ρ.IsSubordinate (fun i => (c i).source)),
          haveI : Fact (1 ≤ ENNReal.ofReal p) :=
            ⟨(ENNReal.one_lt_ofReal.mpr (lt_of_lt_of_le hp₀ hpI.1)).le⟩
          let A := toSobolevChartFamily c hc horient
          let V := SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal p) A
            ENNReal.ofReal_ne_top
          let T := surfaceBoundaryTraceL c hc horient
            (ENNReal.one_lt_ofReal.mpr (lt_of_lt_of_le hp₀ hpI.1)) ENNReal.ofReal_ne_top
          let bulk := surfaceBulk ENNReal.ofReal_ne_top c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric)
            (fun _ => 1) ρ hρ
          ∃ (z u : V) (U : M → ℝ),
            (∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i]
              ℓ ∘ (c i).coordinates.symm) ∧
            T u = T z ∧ (∀ w : V, T w = T z → bulk u ≤ bulk w) ∧
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 U ∧
            (∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i]
              U ∘ (c i).coordinates.symm) ∧
            atlasHolderNorm c 2 α (fun x => U x - ℓ x) ≤ ENNReal.ofReal C * δ ∧
            ∀ x : M, ∃ v : TangentSpace (𝓡∂ 2) x,
              g₀.inner x v v ≤ 1 ∧ s₀ / 2 ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x v := by
  exact Glue.theorem_1_4 c hc horient hcover root hroot hbd κ hκ hκimm G₀ hG₀ a ha g₀ hg₀ hα hα₁ hp₀ hp₀₁

/-! ## Theorem 1.6 (`th:response`, TeX lines 359–363) -/

/-- **Theorem 1.6.**  Let `p ≠ 2` and let `f` be a smooth trace whose (unweighted) solution for
`g₁` is noncritical on `M`: it has a `C¹` representative with nowhere vanishing differential,
boundary included.  If for every smooth real direction `k` the symmetric second responses
`lim_{t→0} (E_j(f+tk) + E_j(f-tk) - 2E_j(f))/t²` of the two reduced energies exist and agree,
then `Φ^* g₂ = g₁` for a smooth diffeomorphism `Φ` fixing `∂M` pointwise. -/
theorem theorem_1_6
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hc)
    (hf : f ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (hnoncritical : ∃ (u : SobolevChartFamily.compatibleSubmodule (p := p)
        (toSobolevChartFamily c hc horient) hpTop) (F : M → ℝ),
      surfaceBoundaryTraceL c hc horient hp hpTop u = f ∧
      ReconstructionWeakSolution hc horient hp hpTop g₁.toContinuousRiemannianMetric ρ hρ u ∧
      ReconstructionNoncriticalRep hc horient hpTop u F)
    (hresponse : ReconstructionSameResponses hc horient hp hpTop
      g₁.toContinuousRiemannianMetric g₂.toContinuousRiemannianMetric ρ hρ f) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
        g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
          g₁.inner x v w := by
  exact Glue.theorem_1_6 c hc horient hcover root hroot hbd hp hpTop hp₂ g₁ g₂ ρ hρ f hf hnoncritical hresponse

/-! ## Theorem 1.7 (`th:genus`, TeX lines 367–398) -/

/-- **Theorem 1.7.**  Fix `1 < p < ∞`, a smooth metric `g`, a smooth positive weight `σ`, the
positively oriented boundary circles `γ k` (`κ` indexes the `b` boundary components; `γ k` has
period one, is injective on a period, and moves in the direction of the boundary orientation
"outward normal first", i.e. along `-∂/∂x₁` in the oriented half-plane charts) and a known smooth
positive boundary density `ds = dens_k(t) |dt|`.

For every smooth function `F` on `M` (its boundary values are the smooth real traces) the
continuous current function `j_F` with `⟨Λ_{p,σ,g}(F), K⟩ = ∫_{∂M} K j_F ds` exists and is
unique.  Put `∂_s F = dens⁻¹ ∂_t F(γ_k t)`.  When `j_F + i ∂_s F` vanishes nowhere, its winding is
`∑_k (θ_k(1) - θ_k(0)) / 2π` for continuous arguments `θ_k`.  Then the maximal winding equals
`-χ(M)` and is attained exactly at the traces whose solution is noncritical on `M`; moreover
`-χ(M) = 2 g_top + b - 2`.

Topology (Tau Ceti): `M` has finite CW type and `χ(M)` is `TauCeti.eulerChar M` (independent of
the `Prop` witness).  `g_top` is `TauCeti.surfaceGenus` (half the rank of rational `H₁`) of the
closed surface obtained by attaching one closed disc along each boundary circle, for every
smooth parametrisation `e` of the boundary circles (one embedded circle per boundary component,
covering `∂M`; at least one such `e` exists); `b = Fintype.card κ`. -/
theorem theorem_1_7
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => (c i).coordinates (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t) :
    let A := toSobolevChartFamily c hc horient
    let V := SobolevChartFamily.compatibleSubmodule (p := p) A hpTop
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let E := surfaceReducedEnergy hp hpTop c hc horient g₀ σ ρ hρ
    let bulk := surfaceBulk hpTop c hc horient g₀ σ ρ hρ
    let Smooth : (M → ℝ) → Prop := fun F => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
    let Represents : V → (M → ℝ) → Prop := fun z F =>
      ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i] F ∘ (c i).coordinates.symm
    let CurrentDensity : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
      ∃ zF : V, Represents zF F ∧ ∀ (K : M → ℝ) (zK : V), Smooth K → Represents zK K →
        fderiv ℝ E (T zF) (T zK) = ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * J k t * dens k t
    let tangential : (M → ℝ) → κ → ℝ → ℝ := fun F k t => deriv (fun s => F (γ k s)) t / dens k t
    let Defined : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      ∀ k t, (J k t, tangential F k t) ≠ (0, 0)
    let ArgumentLift : (M → ℝ) → (κ → ℝ → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J θ =>
      ∀ k, Continuous (θ k) ∧ ∀ t,
        (⟨J k t, tangential F k t⟩ : ℂ) =
          (‖(⟨J k t, tangential F k t⟩ : ℂ)‖ : ℂ) * Complex.exp ((θ k t : ℂ) * Complex.I)
    let wind : (κ → ℝ → ℝ) → ℝ := fun θ => ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi)
    let Noncritical : (M → ℝ) → Prop := fun F =>
      ∃ (zF u : V) (U : M → ℝ), Represents zF F ∧ T u = T zF ∧
        (∀ w : V, T w = T zF → bulk u ≤ bulk w) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x ≠ 0) ∧
        Represents u U
    ∃ hCW : FiniteCWType M,
    let χ : ℤ := @eulerChar M _ hCW
    (∀ F, Smooth F → ∃! J, CurrentDensity F J) ∧
    (∃ F J θ, Smooth F ∧ CurrentDensity F J ∧ Defined F J ∧ ArgumentLift F J θ ∧
      wind θ = -χ) ∧
    (∀ F J θ, Smooth F → CurrentDensity F J → Defined F J → ArgumentLift F J θ →
      wind θ ≤ -χ ∧ (wind θ = -χ ↔ Noncritical F)) ∧
    (∀ F J, Smooth F → CurrentDensity F J → Noncritical F → Defined F J) ∧
    (∃ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) ∧ (∀ i, Injective (e i)) ∧
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧ (⋃ i, range (e i)) = univ) ∧
    ∀ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) → (∀ i, Injective (e i)) →
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) → (⋃ i, range (e i)) = univ →
      -χ = 2 * (surfaceGenus (BoundaryCappedSpace SurfaceExtension.capBoundaryInclusion e) : ℤ) +
        Fintype.card κ - 2 := by
  exact Glue.theorem_1_7 c hc horient hcover root hroot hbd hp hpTop g σ hσ hσpos ρ hρ γ hγ hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos

/-! ## Theorem 11.5 (`th:mixedrecovery`, TeX lines 2942–2952) -/

/-- **Theorem 11.5.**  Let `p < q` be the exponents `2` and `r ≠ 2` in increasing order, so the
common trace space is that of `r* = max(2, r) = q`.  For smooth data `(gⱼ, αⱼ, σⱼ)` the mixed
energy is `½ ∫ αⱼ |du|²_{gⱼ} dV_{gⱼ} + r⁻¹ ∫ σⱼ |du|^r_{gⱼ} dV_{gⱼ}` (weight `α` on the exponent
`2`, weight `σ` on the exponent `r`).  Equality of the full mixed boundary maps holds if and only
if a single smooth diffeomorphism fixing `∂M` pointwise satisfies `α₂ ∘ Φ = α₁` and
`Φ^*(σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁`.  For a known metric both coefficients are
determined. -/
theorem theorem_11_5
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q) {r : ℝ} (hr : r ≠ 2)
    (hexp : (p.toReal = 2 ∧ q.toReal = r) ∨ (p.toReal = r ∧ q.toReal = 2))
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    let sameMixedDN : Prop :=
      ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
        (hρ : ρ.IsSubordinate (fun i => (c i).source)),
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric)
            (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) =
          fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric)
            (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ)
    (sameMixedDN ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        (∀ x, α₂ (Φ x) = α₁ x) ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          σ₂ (Φ x) ^ (2 / (2 - r)) *
              g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            σ₁ x ^ (2 / (2 - r)) * g₁.inner x v w) ∧
    (g₁ = g₂ → sameMixedDN → α₁ = α₂ ∧ σ₁ = σ₂) := by
  exact Glue.theorem_11_5 c hc horient hcover root hroot hbd hp hpTop hq hqTop hlt hr hexp g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

/-! ## Theorem 12.2 (`th:form`, TeX lines 3172–3185, with the definitions of lines 3076–3110) -/

/-- **Theorem 12.2.**  Let `p ≠ 2`, let `F` be smooth with section `z`, and let `u` be the
weighted solution with trace `f = T z`.  Let `Γ ⊆ ∂M` be nonempty and relatively open, and let
`|du|_g ≥ δ > 0` almost everywhere on an open set `W ⊇ Γ` of `M` (a collar over `Γ`).  For a
smooth `K` supported in `W` whose boundary values `k` have compact support in `Γ`, define
`Q_f(k)` as the least value of `∫_M ⟨A dv, dv⟩ dV_g = ∫_M σ C_{g,u}(dv, dv)` (the chart density
`conductivity` contains `√det g` once):

* for `p > 2`, over `v ∈ W^{1,p}` with trace `k` (the minimum over `A^{1/2} dK + 𝓜` equals this
  infimum, `𝓜` being the `L²` closure of `A^{1/2} dW^{1,p}_0`);
* for `1 < p < 2`, over `v ∈ H¹` with the trace of `K`, `dv = 0` a.e. on the critical set `Z`
  and finite energy (this is `K + 𝒱`).

Then `2 (E(f+tk) - E(f) - t⟨Λ(f), k⟩)/t² → Q_f(k)` and the symmetric response tends to
`Q_f(k)` as `t → 0`. -/
theorem theorem_12_2
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : M → ℝ) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F)
    (z u : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient)
      hpTop)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
      F ∘ (c i).coordinates.symm)
    (hu : surfaceBoundaryTraceL c hc horient hp hpTop u = surfaceBoundaryTraceL c hc horient hp hpTop z)
    (humin : ∀ w, surfaceBoundaryTraceL c hc horient hp hpTop w =
        surfaceBoundaryTraceL c hc horient hp hpTop z →
      surfaceBulk hpTop c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ u ≤
        surfaceBulk hpTop c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ w)
    (Γ : Set M) (hΓbd : Γ ⊆ (𝓡∂ 2).boundary M) (hΓne : Γ.Nonempty)
    (hΓopen : IsOpen (Subtype.val ⁻¹' Γ : Set ((𝓡∂ 2).boundary M)))
    (W : Set M) (hW : IsOpen W) (hΓW : Γ ⊆ W) (δ : ℝ) (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ᵐ q ∂(toSobolevChartFamily c hc horient).chartMeasure i,
      (c i).coordinates.symm q ∈ W →
        δ ^ 2 ≤ lengthSq ((SurfaceMetricInCharts.ofIntrinsic c hc
          g.toContinuousRiemannianMetric).coeff i q) (WithLp.ofLp (W1p.gradient (u.1 i) q)))
    (K : M → ℝ) (hK : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ K) (hKW : tsupport K ⊆ W)
    (hKΓ : tsupport (fun y : (𝓡∂ 2).boundary M => K y) ⊆ Subtype.val ⁻¹' Γ)
    (zK : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient)
      hpTop)
    (hzK : ∀ i, (W1p.value (zK.1 i) : ChartPlane → ℝ) =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
      K ∘ (c i).coordinates.symm)
    (zK₂ : SobolevChartFamily.compatibleSubmodule (p := 2) (toSobolevChartFamily c hc horient)
      ENNReal.ofNat_ne_top)
    (hzK₂ : ∀ i, (W1p.value (zK₂.1 i) : ChartPlane → ℝ) =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
      K ∘ (c i).coordinates.symm) :
    let A := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let T₂ := surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c hc horient g₀ σ ρ hρ
    let E := surfaceReducedEnergy hp hpTop c hc horient g₀ σ ρ hρ
    let f := T z
    let k := T zK
    let a : ι → ChartPlane → Fin 2 → ℝ := fun i x => WithLp.ofLp (W1p.gradient (u.1 i) x)
    let density : ι → (Fin 2 → ℝ) → ChartPlane → ℝ := fun i b x =>
      part.weighted i x * (b ⬝ᵥ conductivity p.toReal (g₀.coeff i x) (a i x) *ᵥ b)
    let Q : ℝ :=
      if 2 < p then
        sInf {e | ∃ v : SobolevChartFamily.compatibleSubmodule (p := p) A hpTop,
          T v = k ∧
          (∀ i, Integrable (fun x => density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x)
            (A.chartMeasure i)) ∧
          e = ∑ i, ∫ x, density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x ∂A.chartMeasure i}
      else
        sInf {e | ∃ v : SobolevChartFamily.compatibleSubmodule (p := 2) A ENNReal.ofNat_ne_top,
          T₂ v = T₂ zK₂ ∧
          (∀ i, ∀ᵐ x ∂A.chartMeasure i, a i x = 0 → W1p.gradient (v.1 i) x = 0) ∧
          (∀ i, Integrable (fun x => density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x)
            (A.chartMeasure i)) ∧
          e = ∑ i, ∫ x, density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x ∂A.chartMeasure i}
    Tendsto (fun t : ℝ => 2 / t ^ 2 * (E (f + t • k) - E f - t * fderiv ℝ E f k))
        (𝓝[≠] 0) (𝓝 Q) ∧
      Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 Q) := by
  exact Glue.theorem_12_2 c hc horient hcover root hroot hbd hp hpTop hp₂ g σ hσ hσpos ρ hρ F hF z u hz hu humin Γ hΓbd hΓne hΓopen W hW hΓW δ hδ hcollar K hK hKW hKΓ zK hzK zK₂ hzK₂

end PLaplaceGenus
