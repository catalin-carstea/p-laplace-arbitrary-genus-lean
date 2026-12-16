import WolffDevelopedCorrectionSolution
import WolffSolvePreparedWindow
import WolffPreparedLinearFamily
import WolffPreparedForcingExtension
import WolffPreparedDomainFamily
import WolffPreparedForcingPullback
import Proof.WolffWavelengthSelection

noncomputable section

set_option maxHeartbeats 4200000
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 240000

open Function Filter Matrix MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions Manifold InnerProductSpace ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem weak_chartTests_cast {O O' : Opens E} (hO : O = O') (X : E → E)
    (hTest : ∀ f : 𝓓(O,ℝ), (∫ z in (O : Set E), fderiv ℝ (f : E → ℝ) z (X z)) = 0) :
    ∀ f : 𝓓(O',ℝ), (∫ z in (O' : Set E), fderiv ℝ (f : E → ℝ) z (X z)) = 0 := by
  subst O'
  exact hTest

section Packing

variable {M M₀ ι : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem packDevelopedCorrection {p : ℝ} {κ Φ : M → E} {γ : M → ℝ}
    (hΦ : ContMDiff HS IE ∞ Φ) (hΦI : ∀ x, Injective (mfderiv HS IE Φ x))
    (hΦpos : ∀ x, 0 < (intrinsicAdaptedJacobian κ Φ x).det)
    (D : Opens M) (hD : (D : Set M) ⊆ (HS).interior M)
    (g : ι → OpenPartialHomeomorph M E) (Ω : ι → Opens E)
    (hTarget : ∀ i, (Ω i : Set E) ⊆ (g i).target)
    (hSource : ∀ i, (developingWindowBranch (g i) (Ω i)).source ⊆ (D : Set M))
    (hCover : (D : Set M) ⊆ ⋃ i, (developingWindowBranch (g i) (Ω i)).source)
    (hSheet : ∀ i, EqOn (developingWindowBranch (g i) (Ω i)) Φ
      (developingWindowBranch (g i) (Ω i)).source)
    (j : M₀ → M)
    (hSolved : ∃ u : M → ℝ, ContMDiffOn HS IR 1 u D ∧
      (∀ i (f : 𝓓(Ω i, ℝ)), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ ((g i).symm x))
          ((intrinsicAdaptedJacobian κ Φ ((g i).symm x))⁻¹ᵀ *
            (intrinsicAdaptedJacobian κ Φ ((g i).symm x))⁻¹))
          (WithLp.ofLp (gradient (u ∘ (g i).symm) x))))) = 0) ∧
      ∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn HS IR ∞ u V ∧
        ∀ x ∈ V, mfderiv HS IR u x ≠ 0) :
    ∃ sol : DevelopedCorrectionSolution (ι := ι) p κ γ, ∀ x, j x ∈ sol.regular := by
  obtain ⟨u,hu,hWeak,V,hV,hjV,hSmooth,hNZ⟩ := hSolved
  let sheet (i : ι) := developingWindowBranch (g i) (Ω i)
  refine ⟨⟨Φ,hΦ,hΦI,hΦpos,D,hD,V,hV,u,hu,hSmooth,hNZ,sheet,hSource,hCover,hSheet,?_⟩,hjV⟩
  intro i f
  have hOpens : (⟨(sheet i).target,(sheet i).open_target⟩ : Opens E) = Ω i :=
    Opens.ext (developingWindowBranch_target _ _ (hTarget i))
  exact weak_chartTests_cast hOpens.symm _ (hWeak i) f

end Packing

variable {M M₀ ι P : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M₀] [ChartedSpace H M₀] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Choose the working wavelength from bounds fixed by the prepared profile
and moving atlas, and solve near the original trace surface. -/
theorem exists_solvePreparedDevelopedFamily
    {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {D G : Opens M} (hD : Nonempty D) (hDG : closure (D : Set M) ⊆ G)
    (hG : (G : Set M) ⊆ (HS).interior M)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκI : ∀ x, Injective (mfderiv HS IE κ x))
    {a : M → P} (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    {Jraw : E → E} {b θ : ℝ × P → ℝ} {V : ℝ × (ℝ × (P × ℝ)) → ℝ}
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    (ref : ReferenceDevelopingWindows c e D G)
    (K : ι → Set E) (U : ι → Opens E) (hUK : ∀ i, (U i : Set E) ⊆ K i)
    (hVU : ∀ i, (ref.Vdev i : Set E) ⊆ U i)
    (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ (e i).target)
    (hGCover : (G : Set M) ⊆ ⋃ i, (e i).symm '' (U i : Set E))
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ Jraw b θ V 4)
    (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    (Φ : ℝ → M → E)
    (hΦall : ∀ h, ContMDiff HS IE ∞ (Φ h))
    {ε A₀ T margin C₁ C₂ C_f d_f D_f : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA₀ : 1 ≤ A₀) (hT : 0 ≤ T)
    (hMargin : 0 < margin) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hCf : 0 ≤ C_f) (hdf : 0 < d_f) (hDf : 0 < D_f)
    (hJraw : ContDiff ℝ ∞ Jraw)
    (hRaw : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ K i →
      Jraw =ᶠ[𝓝 (wolffDevelopedProfileCovector h ((Q i).W.curry h)
        (wolffDevelopedFastGraph h q))] radialPFlux p)
    (hU : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IR ∞ (ambientApproximateProfile h κ a V))
    (hQpos : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, 0 < (intrinsicAdaptedJacobian κ (Φ h) x).det)
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hΦI : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hΦEq : ∀ h ∈ Ioc (0 : ℝ) ε, Φ h =
      globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y)))
    (hdet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ (c i).domain →
      0 < (euclideanJacobian (fderiv ℝ (Φ h ∘ (c i).coordinates.symm) q)).det)
    (hslab : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ G, |Φ h x 0| ≤ T)
    (hInt : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).source ⊆ (HS).interior M)
    (hTarget : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).target = F h i '' (U i : Set E))
    (hInverseSmooth : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hJet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ x ∈ F h i '' (U i : Set E),
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
      h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
      h ^ (2 : ℕ) * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A₀)
    (hTotal : ∀ h i,
      F h i '' (U i : Set E) ⊆ (g h i).target ∧
      ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm ∧
      EqOn (g h i) (Φ h) (g h i).source ∧
      Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
        (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source)
    (hVol : ∀ h ∈ Ioc (0 : ℝ) ε, surfaceDevelopingAreaMeasure c (Φ h) ρ ≤
      ENNReal.ofReal C₁ • surfaceDevelopingAreaMeasure c κ ρ)
    (hVol' : ∀ h ∈ Ioc (0 : ℝ) ε, surfaceDevelopingAreaMeasure c κ ρ ≤
      ENNReal.ofReal C₂ • surfaceDevelopingAreaMeasure c (Φ h) ρ)
    (hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (F h i : E → E) =
      euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (hFS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ (F h i : E → E))
    (hForward : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ K i →
      d_f ≤ (fderiv ℝ (F h i : E → E) q).det ∧
      ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ C_f ∧
      h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ C_f)
    (hIDet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i z, z ∈ F h i '' (U i : Set E) →
      D_f⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) z).det|)
    (hClosed : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ ref.L₀ i →
      closedBall (F h i q) margin ⊆ F h i '' (ref.Vdev i : Set E))
    (j : M₀ → M) (hj : ContMDiff HS HS 1 j)
    (hjImm : ∀ x, Injective (mfderiv HS HS j x)) (hjD : ∀ x, j x ∈ D) :
    ∃ sol : DevelopedCorrectionSolution (ι := ι) p κ γ, ∀ x, j x ∈ sol.regular := by
  let μ (h : ℝ) := surfaceDevelopingAreaMeasure c (Φ h) ρ
  let Ω (h : ℝ) (i : ι) := modulatedDevelopingWindow (F h i) (ref.Ωdev i)
  let W (h : ℝ) (i : ι) := modulatedDevelopingWindow (F h i) (ref.Vdev i)
  let Φ₀ (h : ℝ) := globalModulatedDeveloping hp h κ (fun x => b (h,a x)) (fun x => θ (h,a x))
  let u₀ (h : ℝ) := ambientApproximateProfile h κ a V
  have hDG' : D ≤ G := subset_closure.trans hDG
  have hD' : (D : Set M) ⊆ (HS).interior M := fun _ hx => hG (hDG' hx)
  have hTargetWide (h : ℝ) (i : ι) : F h i '' (ref.Vdev i : Set E) ⊆ (g h i).target :=
    (image_mono (hVU i)).trans (hTotal h i).1
  have hID (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) (z : E) (hz : z ∈ W h i) :
      D_f⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) z).det| ∧
        ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) z‖ ≤ A₀ ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) z‖ ≤ A₀ := by
    have hz' := (image_mono (hVU i)) hz
    exact ⟨hIDet h hh i z hz',(hJet h hh i z hz').1,(hJet h hh i z hz').2.1⟩
  have hForcing := exists_preparedForcingExtension hp c hc ho ρ hρ hD hDG κ hκ hκI he hSrc
    ref a γ b θ V Jraw hJraw K hKT (fun i => (hVU i).trans (hUK i)) Q Φ F g hΦall hTargetWide
    (fun h i => (hTotal h i).2.1) (fun h i => (hTotal h i).2.2.1) (fun h i => (hTotal h i).2.2.2)
    hε hε₁ hA₀ hCf hdf hDf hC₁ hC₂ hΦI hVol hVol' hF hFS hInverseSmooth
    (fun h hh i q hq => ⟨(hForward h hh i q (hUK i (hVU i hq))).1,
      (hForward h hh i q (hUK i (hVU i hq))).2⟩) hID
  obtain ⟨J,hJ,η_E,C_E,Cext,hη_E,hη_Eε,hCE,hCext,hErrExt⟩ := hForcing
  have hGeometry := exists_preparedDomainFamily hD ref μ Φ (fun h => (hΦall h).continuous.measurable) F g
    (fun h i => (hTotal h i).2.1) (fun h i => (hTotal h i).2.2.1) (fun h i => (hTotal h i).2.2.2)
    hTargetWide hMargin hClosed J hJ
  obtain ⟨nCover,hWin⟩ := hGeometry
  let linear := exists_preparedLinearFamily hp c hc ho hCover ρ hρ hDG' hG κ hκ hκI γ hγ hγpos e he K U
    hUK hK hKT hGCover Q F g Φ hε hε₁ hA₀ hT hU hQpos hΦ hΦI hΦEq hdet hslab
    (fun h _ i => (hTotal h i).2.2.1) hInt (fun h _ i => (hTotal h i).2.1)
    hTarget hInverseSmooth hJet (fun h _ i => (hTotal h i).2.2.2) hCext
  let Jprincipal := linear.choose
  let hSmoothPrincipal := linear.choose_spec.1
  let η_R := linear.choose_spec.2.choose
  let C_R := linear.choose_spec.2.choose_spec.choose
  let linearSpec := linear.choose_spec.2.choose_spec.choose_spec
  have hJPrincipal := linearSpec.1
  have hη_R := linearSpec.2.1
  have hCR := linearSpec.2.2.2.1
  have hLin := linearSpec.2.2.2.2
  have hChartData := exists_preparedFullDiscRemainderChartData hp Q κ hκ hκI he hK hKT U hUK
    F g hε hε₁ hA₀ (fun h _ i => (hTotal h i).2.1) hInverseSmooth hJet
    (fun h hh => Eq.mp (congrArg (ContMDiff HS IE ∞) (hΦEq h hh)) (hΦ h hh))
  obtain ⟨η_N,H₀,A_N,hη_N,hη_Nε,hH₀,hA_N,hDiscData⟩ := hChartData
  obtain ⟨radius,K_N,hRadius,hKN,hEstimate⟩ := exists_fullDiscSharedEstimate p A_N H₀ hA_N hH₀ nCover
  let ε' := min η_E (min η_R η_N)
  have hε' : 0 < ε' := lt_min hη_E (lt_min hη_R hη_N)
  let Kgap := C_f * protectedCorrectionJetConstant nCover * C_R * (C_E + Real.sqrt 2 * K_N)
  obtain ⟨η,hη,hBudget⟩ := exists_uniform_wolffWavelength hε' hMargin hRadius
    (by norm_num : (0 : ℝ) < 1/2) C_R C_E (Real.sqrt 2 * K_N) Kgap
  let h := η/2
  have hh : h ∈ Ioc (0 : ℝ) η := ⟨half_pos hη,(half_lt_self hη).le⟩
  obtain ⟨hεh,hOne,hTwo,hThree,hSmall,hSelf,hContr,hGap⟩ := hBudget h hh
  have hhE : h ∈ Ioc (0 : ℝ) η_E := ⟨hh.1,hεh.trans (min_le_left ..)⟩
  have hhR : h ∈ Ioc (0 : ℝ) η_R := ⟨hh.1,hεh.trans ((min_le_right ..).trans (min_le_left ..))⟩
  have hhN : h ∈ Ioc (0 : ℝ) η_N := ⟨hh.1,hεh.trans ((min_le_right ..).trans (min_le_right ..))⟩
  have hhε : h ∈ Ioc (0 : ℝ) ε := ⟨hh.1,hhE.2.trans hη_Eε⟩
  have hφ : Φ h = Φ₀ h := hΦEq h hhε
  let : IsFiniteMeasure (μ h) := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc (hΦall h) ρ
  let g' (i : ι) := developingWindowBranch (g h i) (Ω h i)
  obtain ⟨hg',hBranch,hDom,A,hRead,hPatch,hOverlap,hCanonical,⟨windows⟩⟩ := hWin h hhε hTwo
  obtain ⟨err,hErrRead,hErr⟩ := (hErrExt h hhE).1
  let Extension (read : ∀ i, Lp ℝ 2 ((μ h).restrict D) →L[ℝ] ChartValue (Ω h i)) : Prop :=
    ∃ ext : ChartSobolevGraph (Ω h) 2 read →L[ℝ] ChartSobolevGraph (W h) 2 windows.wideRead,
      ∀ (f : ChartSobolevGraph (Ω h) 2 read),
        lpMeasureRestrictionL (Measure.restrict_mono_set (μ h) hDG') (ext f).val.1 = f.val.1 ∧
          Real.sqrt (chartSobolevGraphNormSq h (ext f)) ≤ Cext * Real.sqrt (chartSobolevGraphNormSq h f)
  have hExtension : Extension (J h) := by
    have h := (hErrExt h hhE).2 windows.wideRead windows.wide_exact
    dsimp (config := { failIfUnchanged := false, instances := true }) only [Extension,μ,W,Ω] at h ⊢
    with_reducible exact h
  let canonicalRead := developingAmbientChartReadL (μ h) D A
  have hExtCanonical : Extension canonicalRead := Eq.mp (congrArg Extension hCanonical) hExtension
  obtain ⟨Ext,hExt⟩ := hExtCanonical
  let linearAt := hLin h hhε hhR.2
  have hAnn := linearAt.1
  let linearWindow := linearAt.2 windows hThree canonicalRead Ext hExt
  obtain ⟨R',hR',hTest'⟩ := linearWindow
  let C := Real.sqrt (p-1)
  have hC : C ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hp)).ne'
  let a₂ (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h Jprincipal κ (Φ h) (u₀ h) x i j
  let ℓ := intrinsicPhysicalLogDerivative (Φ h) γ
  let b₁ := surfaceDevelopingPhysicalDrift (Φ h) p h a₂ ℓ
  let d (x : M) := correctionPhysicalMass p h (fun i j => a₂ i j x)
    (fun k i j => surfaceDevelopingDualDerivative (Φ h) k (a₂ i j) x) (fun j => ℓ j x)
  let coeff := intrinsicPhysicalCoefficients_smooth_readout p h C hh.1.ne' hC Jprincipal hSmoothPrincipal
    κ (Φ h) (u₀ h) γ hκ hκI (hΦ h hhε) (hΦI h hhε) (hU h hhε) hγ hγpos (hQpos h hhε)
  let P_D := surfaceDevelopingTransposeEnd c hc hCover (Φ h) (hΦ h hhε) (hΦI h hhε) hD'
    a₂ b₁ d coeff.1 coeff.2.1 coeff.2.2.1
  let L := developingSubdomainAtlasChartReadL (μ h) D A
  let originalTest (t : SurfaceCompactSmoothTests (D : Set M)) :
      Lp ℝ 2 (developingSubdomainMeasure (μ h) D) :=
    developingSubdomainLpEquiv (μ h) D (surfaceCompactSmoothTestsToLp ((μ h).restrict D) t)
  obtain ⟨err',hErrRead',hErrNorm⟩ :=
    exists_preparedForcingPullback (μ h) D A (J h) hCanonical err _ hErrRead h
  have hErr' := hErrNorm.trans_le hErr
  have hΦ₀ : ContMDiff HS IE ∞ (Φ₀ h) := hφ ▸ hΦ h hhε
  have hΦ₀I : ∀ x, Injective (mfderiv HS IE (Φ₀ h) x) := hφ ▸ hΦI h hhε
  have hQpos₀ : ∀ x, 0 < (intrinsicAdaptedJacobian κ (Φ₀ h) x).det := hφ ▸ hQpos h hhε
  have hΦ₀sheet (i : ι) : EqOn (g h i) (Φ₀ h) (g h i).source := hφ ▸ (hTotal h i).2.2.1
  have hOverlap₀ (i j : ι) : (A.overlap i j : Set E) = Φ₀ h '' (Subtype.val '' (A.patch i ∩ A.patch j)) :=
    hφ ▸ hOverlap i j
  let a₀ (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h Jprincipal κ (Φ₀ h) (u₀ h) x i j
  let ℓ₀ := intrinsicPhysicalLogDerivative (Φ₀ h) γ
  let b₀ := surfaceDevelopingPhysicalDrift (Φ₀ h) p h a₀ ℓ₀
  let d₀ (x : M) := correctionPhysicalMass p h (fun i j => a₀ i j x)
    (fun k i j => surfaceDevelopingDualDerivative (Φ₀ h) k (a₀ i j) x) (fun j => ℓ₀ j x)
  let coeff₀ := intrinsicPhysicalCoefficients_smooth_readout p h C hh.1.ne' hC Jprincipal hSmoothPrincipal
    κ (Φ₀ h) (u₀ h) γ hκ hκI hΦ₀ hΦ₀I (hU h hhε) hγ hγpos hQpos₀
  let P₀ := surfaceDevelopingTransposeEnd c hc hCover (Φ₀ h) hΦ₀ hΦ₀I hD'
    a₀ b₀ d₀ coeff₀.1 coeff₀.2.1 coeff₀.2.2.1
  have hP₀ : P₀ = P_D := by
    simp only [P₀,P_D,a₀,a₂,b₀,b₁,d₀,d,ℓ₀,ℓ,← hφ]
  have hTest₀ (f : ChartSobolevGraph (Ω h) 2 L) (t : SurfaceCompactSmoothTests (D : Set M)) :
      ⟪developingNestedSubdomainLpRestrictionL (μ h) windows.subset (R' f).val.1,
        originalTest ((h ^ (2 : ℕ)) • P₀ t)⟫_ℝ = ⟪f.val.1,originalTest t⟫_ℝ := by
    let pairing (P : Module.End ℝ (SurfaceCompactSmoothTests (D : Set M))) : Prop :=
      ⟪developingNestedSubdomainLpRestrictionL (μ h) windows.subset (R' f).val.1,
        originalTest ((h ^ (2 : ℕ)) • P t)⟫_ℝ = ⟪f.val.1,originalTest t⟫_ℝ
    exact Eq.mpr (congrArg pairing hP₀) (hTest' f t)
  have hΩWide (i : ι) : (Ω h i : Set E) ⊆ F h i '' (ref.Vdev i : Set E) :=
    image_mono ((ref.developing_buffers i).2.2.1.trans (ref.developing_buffers i).2.2.2.1)
  have hDetWide (i : ι) (z : E) (hz : z ∈ ref.Vdev i) : 0 < (fderiv ℝ (F h i : E → E) z).det :=
    hdf.trans_le (hForward h hhε i z (hUK i (hVU i hz))).1
  have hVWide (i : ι) : (windows.V i : Set E) ⊆ F h i '' (U i : Set E) :=
    (show (windows.V i : Set E) ⊆ (W h i : Set E) from windows.wide i).trans
      (image_mono (hVU i))
  have hRdata (i : ι) := hDiscData h hhN i (windows.V i) (hVWide i)
  have hGap' : C_f * (protectedCorrectionJetConstant nCover * (C_R * (C_E + Real.sqrt 2 * K_N) * h ^ (3 : ℕ))) < 1/2 := by
    convert hGap using 1
    dsimp only [Kgap]
    ring
  let solveWindow := exists_solvePreparedWindow hp hh.1 hOne c hc hCover κ hκ hκI γ hγ hγpos he hK hKT Q
    hJraw (hRaw h hhε) Jprincipal hSmoothPrincipal hJPrincipal (g h) (F h)
    (fun i => (hTotal h i).2.1) (hF h hhε) (hFS h hhε) (hInverseSmooth h hhε)
    ref.Vdev (fun i => (hVU i).trans (hUK i)) (hTargetWide h) hDetWide hCf
    (fun i z hz => (hForward h hhε i z hz).2.1) hAnn hD hD' (hInt h hhε) A windows
    hΩWide hRead hPatch hBranch hDom j hj hjImm hjD
  let solveCoefficients := solveWindow hΦ₀ hΦ₀I hΦ₀sheet (hU h hhε) hOverlap₀
    coeff₀.1 coeff₀.2.1 coeff₀.2.2.1
  let solveGraphs := solveCoefficients
    (by
      dsimp (config := { failIfUnchanged := false, instances := true }) only
        [Ω,μ,canonicalRead,developingSubdomainAtlasChartReadL] at R' ⊢
      with_reducible exact R')
    (by
      dsimp (config := { failIfUnchanged := false, instances := true }) only
        [Ω,μ,developingSubdomainAtlasChartReadL] at err' ⊢
      with_reducible exact err')
  let hSolved := solveGraphs C_R C_E K_N radius A_N H₀ hCR hKN hSmall
    (by
      dsimp (config := { failIfUnchanged := false, instances := true }) only
        [Ω,μ,canonicalRead,developingSubdomainAtlasChartReadL,id] at hR' ⊢
      with_reducible exact hR')
    (by
      dsimp (config := { failIfUnchanged := false, instances := true }) only
        [Ω,μ,L,originalTest,P₀,a₀,b₀,d₀,ℓ₀,C,u₀,developingSubdomainAtlasChartReadL,id] at hTest₀ ⊢
      with_reducible exact hTest₀)
    (by
      dsimp (config := { failIfUnchanged := false, instances := true }) only
        [Ω,μ,developingSubdomainAtlasChartReadL,id] at hErr' ⊢
      with_reducible exact hErr')
    (by
      dsimp (config := { failIfUnchanged := false, instances := true }) only
        [Ω,μ,developingSubdomainAtlasChartReadL,id] at hErrRead' ⊢
      with_reducible exact hErrRead') hEstimate
    (fun i disc hShape hN => hRdata i _ disc nCover hShape hN) hSelf hContr hGap'
  have hCover' : (D : Set M) ⊆ ⋃ i, (g' i).source := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers (mem_univ (⟨x,hx⟩ : D)))
    have hRead := hPatch i
    rw [hRead] at hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  exact packDevelopedCorrection hΦ₀ hΦ₀I hQpos₀ D hD' (g h) (Ω h)
    (fun i => (hΩWide i).trans (hTargetWide h i)) hBranch hCover'
    (fun i => hφ ▸ hg' i) j hSolved

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_solvePreparedDevelopedFamily
