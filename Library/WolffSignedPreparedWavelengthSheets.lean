import WolffSignedPreparedAtlas
import WolffCarrierPhaseControl
import WolffPreparedWavelengthSheets
import WolffPreparedRadialFluxRead
import WolffAmbientApproximateProfile

noncomputable section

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

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

set_option maxHeartbeats 3500000 in
/-- Fix the atlas and profile selected on the signed carrier. A common
positive wavelength range gives the literal two-window moving sheets, the
physical phase bounds and the exact radial germs at the raw covectors. -/
theorem Data.signedPreparedWavelengthSheets
    (d : Data M) {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hS : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ x, Injective (mfderiv IA IA κ x))
    {n : ℕ} (a₀ : SmoothEmbedding IA 𝓘(ℝ,EP (Fin n)) ∞ d.Space (EP (Fin n)))
    (γ : U → ℝ) (J : E → E) (b θ : ℝ × EP (Fin n) → ℝ)
    (V : ℝ × (ℝ × (EP (Fin n) × ℝ)) → ℝ) (N : ℕ)
    (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ) (hV : ContDiff ℝ ∞ V)
    (hNear : ∀ q s, J =ᶠ[𝓝 (Real.exp (b (0,q)) • fastProfileVector hp (s+θ (0,q)))]
      radialPFlux p) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
    letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    let κS := κ ∘ j
    let γS := γ ∘ j
    let a : S → EP (Fin n) := a₀ ∘ Subtype.val
    let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
    let D₁ : Set S := {x | f x < δ/3}
    let D₂ : Set S := {x | f x < 2*δ/3}
    ∀ [MeasurableSpace S] [BorelSpace S]
      (G : Opens S) (s : Finset S) (c : s → RelativelyCompactSurfaceChart S)
      (ρ : SmoothPartitionOfUnity s HS S univ) (e : s → OpenPartialHomeomorph S E)
      (R₁ : ReferenceDevelopingWindows c e D₁ D₂) (R₂ : ReferenceDevelopingWindows c e D₂ G)
      (Q : ∀ i, PreparedProfileData hp (e i) (R₁.L₁ i ∪ R₂.L₁ i) a γS J b θ V N),
      ContMDiff HS IA ∞ κS → (∀ x, Injective (mfderiv HS IA κS x)) →
      ContMDiff HS 𝓘(ℝ,EP (Fin n)) ∞ a →
      (∀ i, (c i).chart ∈ atlas H S) →
      (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
          ((c i).coordinateChange (c j)).source q).det) →
      ρ.IsSubordinate (fun i => (c i).source) →
      (∀ i q, q ∈ (c i).domain → 0 < (euclideanJacobian
        (fderiv ℝ (κS ∘ (c i).coordinates.symm) q)).det) →
      (∀ i, (e i).source = (c i).source ∩ G ∧ EqOn (e i) κS (e i).source) →
      closure (G : Set S) ⊆ (HS).interior S →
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
  intro _ _ G s c ρ e R₁ R₂ Q hκS hκI ha hc ho hρ hdet he hGi
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  let κS := κ ∘ j
  let a : S → EP (Fin n) := a₀ ∘ Subtype.val
  let K (i : s) := R₁.L₁ i ∪ R₂.L₁ i
  let Φ₀ (h : ℝ) := globalModulatedDeveloping hp h κS (fun x => b (h,a x)) (fun x => θ (h,a x))
  have hSmooth (h : ℝ) : ContMDiff HS IR ∞ (ambientApproximateProfile h κS a V) :=
    contMDiff_ambientApproximateProfile h κS a V hκS ha hV
  have hSrc (i : s) : (e i).source ⊆ (c i).source ∩ (HS).interior S := by
    rw [(he i).1]
    exact inter_subset_inter_right _ (subset_closure.trans hGi)
  have hK (i : s) : IsCompact (K i) :=
    (R₁.developing_buffers i).2.1.union (R₂.developing_buffers i).2.1
  have hRad := eventually_preparedProfile_radialFluxRead Q hK hNear
  obtain ⟨r,hr,hRadBall⟩ := Metric.mem_nhds_iff.mp hRad
  have hPhase := d.enlargedSublevel_wolffPhaseControl hδ hp U hU hS κ hκ hImm
    (a₀ : d.Space → EP (Fin n)) a₀.contMDiff b θ hb hθ c hc hdet ρ
  obtain ⟨ε₀,T,L,B,hε₀,_hOne₀,hT,hL,hB,hPhaseAll⟩ := hPhase
  have hSheets := exists_preparedWavelengthSheets hp c hc ho ρ hρ κS hκS hκI e
    (fun i => (he i).2) hSrc R₁ R₂ Q hε₀
    (fun h hh => (hPhaseAll h hh).1) (fun h hh => (hPhaseAll h hh).2.1)
  obtain ⟨ε₁,m,A,C,d₀,D₀,Φ,F,g,hε₁,hε₁₀,hOne,hm,hA,hC,hd,hD,hΦ,hAll,hWindow⟩ := hSheets
  let ε := min ε₁ (r/2)
  have hε : 0 < ε := lt_min hε₁ (half_pos hr)
  refine ⟨hSmooth,ε,m,A,C,d₀,D₀,T,L,B,Φ,F,g,hε,(min_le_left ..).trans hOne,hm,hA,hC,hd,hD,
    hT,hL,hB,hΦ,hAll,?_⟩
  intro h hh
  have hh₁ : h ∈ Ioc (0 : ℝ) ε₁ := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have hh₀ : h ∈ Ioc (0 : ℝ) ε₀ := ⟨hh.1,hh₁.2.trans hε₁₀⟩
  have hhR : h ∈ ball (0 : ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh.1]
    exact (hh.2.trans (min_le_right ..)).trans_lt (half_lt_self hr)
  have hTrue := hWindow h hh₁
  have hCtrl := hPhaseAll h hh₀
  have hEq : Φ h = Φ₀ h := hTrue.1
  refine ⟨hEq,?_,?_,?_,?_,?_,?_,fun i => ⟨hRadBall hhR i,(hTrue.2 i)⟩⟩
  · rw [hEq]
    exact hCtrl.2.1
  · rw [hEq]
    exact hCtrl.2.2.1
  · rw [hEq]
    exact hCtrl.2.2.2.1
  · rw [hEq]
    exact hCtrl.2.2.2.2.1
  · rw [hEq]
    exact hCtrl.2.2.2.2.2.1
  · rw [hEq]
    exact hCtrl.2.2.2.2.2.2

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.signedPreparedWavelengthSheets
