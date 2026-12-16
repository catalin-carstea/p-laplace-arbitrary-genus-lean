import WolffPreparedAdjointApplication
import WolffIntrinsicPhysicalInverse
import WolffPreparedLinearAtWavelength
import WolffActualReferenceMovingTransitions

noncomputable section

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

open Function Filter MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Choose the linear correction bound before the wavelength and the
full-disc atlas. The intrinsic inverse, its graph lift and the exact
forcing extension use the same prepared profiles and area. -/
theorem exists_preparedLinearFamily
    {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {D G : Opens M} (hDG : D ≤ G) (hG : (G : Set M) ⊆ (HS).interior M)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκI : ∀ x, Injective (mfderiv HS IE κ x))
    {a : M → P} (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    {Jraw : E → E} {b θ : ℝ × P → ℝ} {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (K : ι → Set E) (U : ι → Opens E) (hUK : ∀ i, (U i : Set E) ⊆ K i)
    (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ (e i).target)
    (hGCover : (G : Set M) ⊆ ⋃ i, (e i).symm '' (U i : Set E))
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ Jraw b θ V N)
    (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    (Φ : ℝ → M → E)
    {ε A₀ T : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA₀ : 1 ≤ A₀) (hT : 0 ≤ T)
    (hU : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IR ∞ (ambientApproximateProfile h κ a V))
    (hQpos : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, 0 < (intrinsicAdaptedJacobian κ (Φ h) x).det)
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hΦI : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hΦEq : ∀ h ∈ Ioc (0 : ℝ) ε, Φ h =
      globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y)))
    (hdet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ (c i).domain →
      0 < (euclideanJacobian (fderiv ℝ (Φ h ∘ (c i).coordinates.symm) q)).det)
    (hslab : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ G, |Φ h x 0| ≤ T)
    (hg : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (g h i) (Φ h) (g h i).source)
    (hInt : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).source ⊆ (HS).interior M)
    (hInv : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hTarget : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).target = F h i '' (U i : Set E))
    (hInverseSmooth : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hJet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ x ∈ F h i '' (U i : Set E),
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
      h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
      h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A₀)
    (hArea : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
        (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source)
    {Cext : ℝ} (hCext : 0 ≤ Cext) : (by
      exact
        let u (h : ℝ) := ambientApproximateProfile h κ a V
        let C := Real.sqrt (p-1)
        let hC : C ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hp)).ne'
        let μ (h : ℝ) := surfaceDevelopingAreaMeasure c (Φ h) ρ
        let hD : (D : Set M) ⊆ (HS).interior M := fun _ hx => hG (hDG hx)
        ∃ (Jprincipal : E → E) (hJ : ContDiff ℝ ∞ Jprincipal) (η C_R : ℝ),
          (∀ w, (1/4 : ℝ) < ‖w‖ → Jprincipal =ᶠ[𝓝 w] radialPFlux p) ∧
          0 < η ∧ η ≤ ε ∧ 0 ≤ C_R ∧
          ∀ h (hhε : h ∈ Ioc (0 : ℝ) ε), h ≤ η →
            letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc (hΦ h hhε) ρ
            let a (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h Jprincipal κ (Φ h) (u h) x i j
            let ℓ := intrinsicPhysicalLogDerivative (Φ h) γ
            let b := surfaceDevelopingPhysicalDrift (Φ h) p h a ℓ
            let d (x : M) := correctionPhysicalMass p h (fun i j => a i j x)
              (fun k i j => surfaceDevelopingDualDerivative (Φ h) k (a i j) x) (fun i => ℓ i x)
            let coeff := intrinsicPhysicalCoefficients_smooth_readout p h C hhε.1.ne' hC Jprincipal hJ
              κ (Φ h) (u h) γ hκ hκI (hΦ h hhε) (hΦI h hhε) (hU h hhε) hγ hγpos (hQpos h hhε)
            let P_D : Module.End ℝ (SurfaceCompactSmoothTests (D : Set M)) :=
              surfaceDevelopingTransposeEnd c hc hCover (Φ h) (hΦ h hhε) (hΦI h hhε)
              hD a b d coeff.1 coeff.2.1 coeff.2.2.1
            let originalTest (t : SurfaceCompactSmoothTests (D : Set M)) :
                Lp ℝ 2 (developingSubdomainMeasure (μ h) D) :=
              developingSubdomainLpEquiv (μ h) D (surfaceCompactSmoothTestsToLp ((μ h).restrict D) t)
            let transposeTest (t : SurfaceCompactSmoothTests (D : Set M)) :
                Lp ℝ 2 (developingSubdomainMeasure (μ h) D) :=
              developingSubdomainLpEquiv (μ h) D
                (surfaceCompactSmoothTestsToLp ((μ h).restrict D) ((h ^ (2 : ℕ)) • P_D t))
            (∀ i q, q ∈ K i → (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp ((Q i).B.curry h)
              ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖) ∧
            ∀ {Ω W : ι → Opens E} {A : DevelopingScalarAtlas (developingSubdomainMeasure (μ h) D) Ω}
              {δ : ℝ} {m : ℕ} (windows : PreparedCorrectionWindows (μ h) D G Ω W (g h) A δ h m),
              3*h ≤ δ/2 →
              ∀ (J : ∀ i, Lp ℝ 2 ((μ h).restrict D) →L[ℝ] ChartValue (Ω i))
                (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph W 2 windows.wideRead),
              (∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set (μ h) hDG) (Ext f).val.1 = f.val.1 ∧
                Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤ Cext * Real.sqrt (chartSobolevGraphNormSq h f)) →
              ∃ R : ChartSobolevGraph Ω 2 (developingSubdomainChartRead (μ h) D J) →L[ℝ]
                  ChartSobolevGraph windows.V 4 (developingAtlasChartReadL windows.atlas),
                (∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f) ∧
                ∀ (f : ChartSobolevGraph Ω 2 (developingSubdomainChartRead (μ h) D J)) (t : SurfaceCompactSmoothTests (D : Set M)),
                  ⟪developingNestedSubdomainLpRestrictionL (μ h) windows.subset (R f).val.1,
                    transposeTest t⟫_ℝ = ⟪f.val.1, originalTest t⟫_ℝ) := by
  intro u C hC μ hD
  have hCov : (univ : Set M) ⊆ ⋃ i, (c i).source := by
    rw [← hCover]
    exact iUnion_mono fun i => (c i).innerSource_subset_source
  have adjoint := exists_preparedAdjointErrors hp c hc hCov κ hκ hκI γ hγ hγpos e he K U hUK hK hKT
      G hGCover Q F g Φ hε hε₁ hA₀ hU hQpos hΦ hΦI hΦEq hg hInt hInv hTarget hInverseSmooth hJet
  let Jprincipal := adjoint.choose
  let η₀ := adjoint.choose_spec.choose
  let Cerr := adjoint.choose_spec.choose_spec.choose
  let C₄ := adjoint.choose_spec.choose_spec.choose_spec.choose
  let hAdjoint := adjoint.choose_spec.choose_spec.choose_spec.choose_spec
  have hJ := hAdjoint.1
  have hRad := hAdjoint.2.1
  have hη₀ := hAdjoint.2.2.1
  have hη₀ε := hAdjoint.2.2.2.1
  have hErr := hAdjoint.2.2.2.2.1
  have hC₄ := hAdjoint.2.2.2.2.2.1
  have hAdj := hAdjoint.2.2.2.2.2.2
  have hDom {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) η₀) : h ∈ Ioc (0 : ℝ) ε := ⟨hh.1,hh.2.trans hη₀ε⟩
  have inverse := exists_intrinsicPhysicalDistributionalL2RightInverse (B := Cerr) c hc ho hCover ρ hρ hG
      p C (zero_lt_one.trans hp) hC Jprincipal hJ κ Φ u γ hκ hκI hγ hγpos hη₀ hT hErr
      (fun h hh => hΦ h (hDom hh)) (fun h hh => hΦI h (hDom hh)) (fun h hh => hU h (hDom hh))
      (fun h hh => hQpos h (hDom hh)) (fun h hh => hdet h (hDom hh)) (fun h hh => hslab h (hDom hh))
      (fun h hh => (hAdj h hh).2.2.2)
  let η := inverse.choose
  let C₀ := inverse.choose_spec.choose
  let inverseSpec := inverse.choose_spec.choose_spec
  have hη := inverseSpec.1
  have hηη₀ := inverseSpec.2.1
  have hC₀ := inverseSpec.2.2.1
  have hInverse := inverseSpec.2.2.2
  let C_R := wolffDirectGraphH4Constant M ι hC₄ C₀ * Cext
  have hCR : 0 ≤ C_R := mul_nonneg (Real.sqrt_nonneg _) hCext
  refine ⟨Jprincipal,hJ,η,C_R,hRad,hη,hηη₀.trans hη₀ε,hCR,?_⟩
  intro h hhε hηh
  have hh : h ∈ Ioc (0 : ℝ) η₀ := ⟨hhε.1,hηh.trans hηη₀⟩
  have hData := hAdj h hh
  refine ⟨hData.2.1,?_⟩
  intro Ω W A δ m windows hDisc J Ext hExt
  let L (i : ι) (j : Fin 2) := fun z =>
    fderiv ℝ ((Real.log ∘ (Q i).Γ) ∘ (F h i).symm) z (chartAxis j)
  have hL (i : ι) (j : Fin 2) : EqOn (L i j)
      (intrinsicPhysicalLogDerivative (Φ h) γ j ∘ (g h i).symm) (W i) :=
    ((hData.1 i).2 j).mono (windows.wide_target i)
  let atWavelength := hInverse h hh hηh
  let R₀ := atWavelength.choose
  have hR₀ := atWavelength.choose_spec.1
  have hDist := atWavelength.choose_spec.2.1
  let aPhysical (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h Jprincipal κ (Φ h) (u h) x i j
  let logDerivative := intrinsicPhysicalLogDerivative (Φ h) γ
  let B (i : ι) := intrinsicPhysicalPrincipal C h Jprincipal κ (Φ h) (u h) ∘ (g h i).symm
  have coefficientSmooth := intrinsicPhysicalCoefficients_smooth_readout p h C hhε.1.ne' hC Jprincipal hJ
    κ (Φ h) (u h) γ hκ hκI (hΦ h hhε) (hΦI h hhε) (hU h hhε) hγ hγpos (hQpos h hhε)
  have atWindow := PreparedCorrectionWindows.exists_preparedLinearAtWavelength
    (Cext := Cext) c hc hCover (Φ h)
    (hΦ h hhε) (hΦI h hhε) ρ hDG hD windows (hg h hhε) (hInt h hhε) (hArea h hhε)
    hG p aPhysical logDerivative coefficientSmooth.1 B L (fun _ _ _ _ _ => rfl) hL
    coefficientSmooth.2.1 coefficientSmooth.2.2.1 R₀ hC₄ hC₀.le hhε.1 (hhε.2.trans hε₁) hDisc hR₀
    hData.2.2.1 hDist J (by
      have extension := Ext
      dsimp (config := { failIfUnchanged := false, instances := true }) only [μ] at extension ⊢
      with_reducible exact extension) hExt
  refine Exists.elim atWindow fun R hWindow => ?_
  refine ⟨(by
      dsimp (config := { failIfUnchanged := false, instances := true }) only [μ] at R ⊢
      with_reducible exact R), ?_, ?_⟩
  · have hBound := hWindow.1
    dsimp (config := { failIfUnchanged := false, instances := true }) only [C_R, μ, id] at hBound ⊢
    with_reducible exact hBound
  · have hPairing := hWindow.2
    dsimp (config := { failIfUnchanged := false, instances := true })
      only [μ, aPhysical, logDerivative, id] at hPairing ⊢
    with_reducible exact hPairing

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedLinearFamily
