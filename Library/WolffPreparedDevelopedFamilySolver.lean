import WolffSignedPreparedAtlasWithWavelengths
import WolffDevelopedCorrectionSolution

noncomputable section

set_option maxHeartbeats 8500000
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Function Filter Matrix MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions Manifold InnerProductSpace ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The exact prepared-family solver interface consumed by the signed
carrier driver. -/
abbrev PreparedDevelopedFamilySolver : Prop :=
  ∀ {M M₀ ι P : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M₀] [ChartedSpace H M₀] [Nonempty M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M],
  ∀
    {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (_hc : ∀ i, (c i).chart ∈ atlas H M)
    (_ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (_hCover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (_hρ : ρ.IsSubordinate (fun i => (c i).source))
    {D G : Opens M} (_hD : Nonempty D) (_hDG : closure (D : Set M) ⊆ G)
    (_hG : (G : Set M) ⊆ (HS).interior M)
    (κ : M → E) (_hκ : ContMDiff HS IE ∞ κ) (_hκI : ∀ x, Injective (mfderiv HS IE κ x))
    {a : M → P} (γ : M → ℝ) (_hγ : ContMDiff HS IR ∞ γ) (_hγpos : ∀ x, 0 < γ x)
    {Jraw : E → E} {b θ : ℝ × P → ℝ} {V : ℝ × (ℝ × (P × ℝ)) → ℝ}
    (e : ι → OpenPartialHomeomorph M E) (_he : ∀ i, EqOn (e i) κ (e i).source)
    (_hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    (ref : ReferenceDevelopingWindows c e D G)
    (K : ι → Set E) (U : ι → Opens E) (_hUK : ∀ i, (U i : Set E) ⊆ K i)
    (_hVU : ∀ i, (ref.Vdev i : Set E) ⊆ U i)
    (_hK : ∀ i, IsCompact (K i)) (_hKT : ∀ i, K i ⊆ (e i).target)
    (_hGCover : (G : Set M) ⊆ ⋃ i, (e i).symm '' (U i : Set E))
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ Jraw b θ V 4)
    (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    (Φ : ℝ → M → E)
    (_hΦall : ∀ h, ContMDiff HS IE ∞ (Φ h))
    {ε A₀ T margin C₁ C₂ C_f d_f D_f : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1) (_hA₀ : 1 ≤ A₀) (_hT : 0 ≤ T)
    (_hMargin : 0 < margin) (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (_hCf : 0 ≤ C_f) (_hdf : 0 < d_f) (_hDf : 0 < D_f)
    (_hJraw : ContDiff ℝ ∞ Jraw)
    (_hRaw : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ K i →
      Jraw =ᶠ[𝓝 (wolffDevelopedProfileCovector h ((Q i).W.curry h)
        (wolffDevelopedFastGraph h q))] radialPFlux p)
    (_hU : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IR ∞ (ambientApproximateProfile h κ a V))
    (_hQpos : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, 0 < (intrinsicAdaptedJacobian κ (Φ h) x).det)
    (_hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (_hΦI : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (_hΦEq : ∀ h ∈ Ioc (0 : ℝ) ε, Φ h =
      globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y)))
    (_hdet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ (c i).domain →
      0 < (euclideanJacobian (fderiv ℝ (Φ h ∘ (c i).coordinates.symm) q)).det)
    (_hslab : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ G, |Φ h x 0| ≤ T)
    (_hInt : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).source ⊆ (HS).interior M)
    (_hTarget : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).target = F h i '' (U i : Set E))
    (_hInverseSmooth : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (_hJet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ x ∈ F h i '' (U i : Set E),
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
      h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
      h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A₀)
    (_hTotal : ∀ h i,
      F h i '' (U i : Set E) ⊆ (g h i).target ∧
      ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm ∧
      EqOn (g h i) (Φ h) (g h i).source ∧
      Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
        (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source)
    (_hVol : ∀ h ∈ Ioc (0 : ℝ) ε, surfaceDevelopingAreaMeasure c (Φ h) ρ ≤
      ENNReal.ofReal C₁ • surfaceDevelopingAreaMeasure c κ ρ)
    (_hVol' : ∀ h ∈ Ioc (0 : ℝ) ε, surfaceDevelopingAreaMeasure c κ ρ ≤
      ENNReal.ofReal C₂ • surfaceDevelopingAreaMeasure c (Φ h) ρ)
    (_hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (F h i : E → E) =
      euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (_hFS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ (F h i : E → E))
    (_hForward : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ K i →
      d_f ≤ (fderiv ℝ (F h i : E → E) q).det ∧
      ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ C_f ∧
      h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ C_f)
    (_hIDet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i z, z ∈ F h i '' (U i : Set E) →
      D_f⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) z).det|)
    (_hClosed : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ ref.L₀ i →
      closedBall (F h i q) margin ⊆ F h i '' (ref.Vdev i : Set E))
    (j : M₀ → M) (_hj : ContMDiff HS HS 1 j)
    (_hjImm : ∀ x, Injective (mfderiv HS HS j x)) (_hjD : ∀ x, j x ∈ D),
    ∃ sol : DevelopedCorrectionSolution (ι := ι) p κ γ, ∀ x, j x ∈ sol.regular

end PLaplaceGenus.Wolff
