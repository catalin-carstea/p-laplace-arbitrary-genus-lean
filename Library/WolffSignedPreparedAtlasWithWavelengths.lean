import WolffSignedPreparedWavelengthSheets

noncomputable section

set_option maxHeartbeats 4300000

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "EP" => EuclideanSpace ℝ

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)]

/-- Choose both prepared reference-window families on the signed carrier
once and use the same profile and radial cutoff at every permitted wavelength. -/
theorem Data.exists_signedPreparedAtlasWithWavelengths
    (d : Data M) {δ p : ℝ} (hδ : 0 < δ) (hδa : δ < d.a) (hp : 1 < p)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hS : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (hConn : IsConnected {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ x, Injective (mfderiv IA IA κ x))
    (γ : U → ℝ) (hγ : ContMDiff IA IR ∞ γ) (hγpos : ∀ x, 0 < γ x) (N : ℕ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
    letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    let κS := κ ∘ j
    let γS := γ ∘ j
    let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
    let D₁ : Set S := {x | f x < δ/3}
    let D₂ : Set S := {x | f x < 2*δ/3}
    ∀ [MeasurableSpace S] [BorelSpace S],
    ∃ (G : Opens S) (n : ℕ)
      (a₀ : SmoothEmbedding IA 𝓘(ℝ,EP (Fin n)) ∞ d.Space (EP (Fin n)))
      (J : E → E) (b θ : ℝ × EP (Fin n) → ℝ)
      (V : ℝ × (ℝ × (EP (Fin n) × ℝ)) → ℝ)
      (s : Finset S) (c : s → RelativelyCompactSurfaceChart S)
      (ρ : SmoothPartitionOfUnity s HS S univ) (e : s → OpenPartialHomeomorph S E)
      (R₁ : ReferenceDevelopingWindows c e D₁ D₂) (R₂ : ReferenceDevelopingWindows c e D₂ G),
      ∃ Q : ∀ i, PreparedProfileData hp (e i) (R₁.L₁ i ∪ R₂.L₁ i)
        (a₀ ∘ Subtype.val) γS J b θ V N,
      let a := a₀ ∘ Subtype.val
      ContMDiff HS IA ∞ κS ∧ (∀ x, Injective (mfderiv HS IA κS x)) ∧
      ContMDiff HS IR ∞ γS ∧ (∀ x, 0 < γS x) ∧ ContMDiff HS 𝓘(ℝ,EP (Fin n)) ∞ a ∧
      ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ V ∧
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ q s,
        J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p) ∧
      (∀ i, (c i).chart ∈ atlas H S) ∧
      (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
          ((c i).coordinateChange (c j)).source q).det) ∧
      (⋃ i, (c i).innerSource) = univ ∧ ρ.IsSubordinate (fun i => (c i).source) ∧
      (∀ i q, q ∈ (c i).domain → 0 < (euclideanJacobian (fderiv ℝ (κS ∘ (c i).coordinates.symm) q)).det) ∧
      (∀ i, (e i).source = (c i).source ∩ G ∧ EqOn (e i) κS (e i).source) ∧
      closure (G : Set S) ⊆ (HS).interior S ∧ closure D₂ ⊆ G ∧
      let K (i : s) := R₁.L₁ i ∪ R₂.L₁ i
      let W (i : s) := R₁.Vdev i ⊔ R₂.Vdev i
      let Φ₀ (h : ℝ) := globalModulatedDeveloping hp h κS (fun x => b (h,a x)) (fun x => θ (h,a x))
      (∀ h, ContMDiff HS IR ∞ (ambientApproximateProfile h κS a V)) ∧
      ∃ (ε margin A C d₀ D₀ T L B : ℝ) (Φ : ℝ → S → E)
        (F : ℝ → s → E ≃ₜ E) (g : ℝ → s → OpenPartialHomeomorph S E),
        0 < ε ∧ ε ≤ 1 ∧ 0 < margin ∧ 1 ≤ A ∧ 0 ≤ C ∧ 0 < d₀ ∧ 0 < D₀ ∧
        0 ≤ T ∧ 0 < L ∧ 0 < B ∧
        (∀ h, ContMDiff HS IA ∞ (Φ h)) ∧
        (∀ h i,
          F h i '' (W i : Set E) ⊆ (g h i).target ∧
          ((g h i).symm : E → S) = (e i).symm ∘ (F h i).symm ∧
          EqOn (g h i) (Φ h) (g h i).source ∧
          Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
            (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source) ∧
        ∀ h ∈ Ioc (0 : ℝ) ε,
          Φ h = Φ₀ h ∧
          (∀ x, Injective (mfderiv HS IA (Φ h) x)) ∧
          (∀ x, L ≤ (intrinsicAdaptedJacobian κS (Φ h) x).det) ∧
          (∀ x, |Φ h x 0| ≤ T) ∧
          (∀ i q, q ∈ (c i).domain → 0 < (euclideanJacobian
            (fderiv ℝ (Φ h ∘ (c i).coordinates.symm) q)).det) ∧
          surfaceDevelopingAreaMeasure c (Φ h) ρ ≤
            ENNReal.ofReal B • surfaceDevelopingAreaMeasure c κS ρ ∧
          surfaceDevelopingAreaMeasure c κS ρ ≤
            ENNReal.ofReal L⁻¹ • surfaceDevelopingAreaMeasure c (Φ h) ρ ∧
          ∀ i,
            (∀ q ∈ K i, J =ᶠ[𝓝 (wolffDevelopedProfileCovector h ((Q i).W.curry h)
              (wolffDevelopedFastGraph h q))] radialPFlux p) ∧
            (g h i).source = (e i).symm '' (W i : Set E) ∧
            (g h i).target = F h i '' (W i : Set E) ∧
            (F h i : E → E) =
              euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h) ∧
            ContDiff ℝ ∞ (F h i : E → E) ∧ ContDiff ℝ ∞ ((F h i).symm : E → E) ∧
            (∀ q ∈ K i, d₀ ≤ (fderiv ℝ (F h i : E → E) q).det ∧
              (fderiv ℝ (F h i : E → E) q).det ≤ D₀ ∧
              ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ C ∧
              h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ C) ∧
            (∀ x ∈ F h i '' (W i : Set E),
              D₀⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) x).det| ∧
              ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
              h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A ∧
              h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A) ∧
            (∀ q ∈ R₁.L₀ i, closedBall (F h i q) margin ⊆ F h i '' (R₁.Vdev i : Set E)) ∧
            (∀ q ∈ R₂.L₀ i, closedBall (F h i q) margin ⊆ F h i '' (R₂.Vdev i : Set E)) := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  let : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
  let hMax : letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
      IsManifold HS ∞ S := surfaceMaximalChartedSpace_isManifold
  let : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
  let : IsManifold HS ∞ S := hMax
  dsimp only
  intro _ _
  have hAtlas := d.exists_signedPreparedAtlas hδ hδa hp U hU hS hConn κ hκ hImm γ hγ hγpos N
  obtain ⟨G,n,a₀,J,b,θ,V,s,c,ρ,e,R₁,R₂,hκS,hκI,hγS,hγP,ha,hJ,hb,hθ,hV,hNear,
    hc,ho,hCover,hρ,hdet,he,hGi,hD₂G,⟨Q⟩⟩ := hAtlas
  have hWindow := d.signedPreparedWavelengthSheets hδ hp U hU hS κ hκ hImm a₀ γ J b θ V N
    hb hθ hV hNear.self_of_nhds G s c ρ e R₁ R₂ Q hκS hκI ha hc ho hρ hdet he hGi
  exact ⟨G,n,a₀,J,b,θ,V,s,c,ρ,e,R₁,R₂,Q,hκS,hκI,hγS,hγP,ha,hJ,hb,hθ,hV,hNear,
    hc,ho,hCover,hρ,hdet,he,hGi,hD₂G,hWindow⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_signedPreparedAtlasWithWavelengths
