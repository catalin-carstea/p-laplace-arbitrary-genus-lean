import WolffPhysicalChartCorrectionAtWavelength
import WolffPreparedPhysicalWeakIntrinsicRemainder
import WolffPreparedSmoothCorrection

noncomputable section

set_option maxHeartbeats 1200000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Filter Function Matrix MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M N ι P : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [ChartedSpace H N] [Fintype ι]

/-- The chosen wavelength retains the same physical field from the
tested inverse through its protected smooth noncritical representative. -/
theorem exists_solvePreparedWindow
    {p h : ℝ} (hp : 1 < p) (hh : 0 < h) (hOne : h ≤ 1)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M) (hCover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκI : ∀ x, Injective (mfderiv HS IE κ x))
    (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, EqOn (e i) κ (e i).source)
    {K : ι → Set E} (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ (e i).target)
    {slow : M → P} {J₀ : E → E} {b θ : ℝ × P → ℝ} {V : ℝ × (ℝ × (P × ℝ)) → ℝ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) slow γ J₀ b θ V 4)
    (hJ₀ : ContDiff ℝ ∞ J₀)
    (hRad : ∀ i q, q ∈ K i → J₀ =ᶠ[𝓝 (wolffDevelopedProfileCovector h ((Q i).W.curry h)
      (wolffDevelopedFastGraph h q))] radialPFlux p)
    (Jprincipal : E → E) (hJ : ContDiff ℝ ∞ Jprincipal)
    (hJAnn : ∀ w : E, (1/4 : ℝ) < ‖w‖ → Jprincipal =ᶠ[𝓝 w] radialPFlux p)
    (g : ι → OpenPartialHomeomorph M E) (F : ι → E ≃ₜ E)
    (hInverse : ∀ i, ((g i).symm : E → M) = (e i).symm ∘ (F i).symm)
    (hF : ∀ i, (F i : E → E) =
      euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (hFS : ∀ i, ContDiff ℝ ∞ (F i : E → E)) (hInv : ∀ i, ContDiff ℝ ∞ ((F i).symm : E → E))
    (O : ι → Opens E) (hOK : ∀ i, (O i : Set E) ⊆ K i)
    (hOT : ∀ i, F i '' (O i : Set E) ⊆ (g i).target)
    (hDet : ∀ i q, q ∈ O i → 0 < (fderiv ℝ (F i : E → E) q).det)
    {C_forward : ℝ} (hC : 0 ≤ C_forward)
    (hForward : ∀ i q, q ∈ K i → ‖iteratedFDeriv ℝ 1 (F i : E → E) q‖ ≤ C_forward)
    (hAnn : ∀ i q, q ∈ K i → (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp ((Q i).B.curry h)
      ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖)
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D G : Opens M} (hD : Nonempty D)
    (hDInt : (D : Set M) ⊆ (HS).interior M)
    (hgInt : ∀ i, (g i).source ⊆ (HS).interior M)
    {Ω W : ι → Opens E} {δ : ℝ} {m : ℕ}
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (windows : PreparedCorrectionWindows μ D G Ω W g A δ h m)
    (hΩ : ∀ i, (Ω i : Set E) ⊆ F i '' (O i : Set E))
    (hRead : ∀ i q, q ∈ Ω i → (A.read i q : M) = (g i).symm q)
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (developingWindowBranch (g i) (Ω i)).source)
    (hBranch : ∀ i, (developingWindowBranch (g i) (Ω i)).source ⊆ (D : Set M))
    (hDom : Ω = fun i => developingBranchDomain ((developingWindowBranch (g i) (Ω i)).subtypeRestr hD))
    (j : N → M) (hj : ContMDiff HS HS 1 j)
    (hjImm : ∀ x, Injective (mfderiv HS HS j x)) (hjD : ∀ x, j x ∈ D) :
    (by
      exact
        let Φ := globalModulatedDeveloping hp h κ (fun x => b (h,slow x)) (fun x => θ (h,slow x))
        let u₀ := ambientApproximateProfile h κ slow V
        let C := Real.sqrt (p-1)
        let X (x : M) := intrinsicAdaptedJacobian κ Φ x
        let Xloc (i : ι) (z : E) := parametricAdaptedJacobian hp (Q i).B (Q i).Θ
          (h,(F i).symm z,(F i).symm z 1/h)
        let a (x : M) := intrinsicNormalizedBackground h κ Φ u₀ x
        let P (k : Fin 2 × Fin 2) (x : M) := (X x)ᵀ k.1 k.2
        let Wgt (k : Fin 2 × Fin 2) (x : M) := (γ x * (X x).det⁻¹) * X x k.1 k.2
        let q (x : M) := (C * γ x)⁻¹
        let L := developingSubdomainAtlasChartReadL μ D A
        let Vread := developingAtlasChartReadL windows.atlas
        ∀ (hΦ : ContMDiff HS IE ∞ Φ) (hΦI : ∀ x, Injective (mfderiv HS IE Φ x)),
          (∀ i, EqOn (g i) Φ (g i).source) → ContMDiff HS IR ∞ u₀ →
          (∀ i j, (A.overlap i j : Set E) = Φ '' (Subtype.val '' (A.patch i ∩ A.patch j))) →
        let a₂ (j k : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h Jprincipal κ Φ u₀ x j k
        let ℓ := intrinsicPhysicalLogDerivative Φ γ
        let b₁ := surfaceDevelopingPhysicalDrift Φ p h a₂ ℓ
        let d (x : M) := correctionPhysicalMass p h (fun j k => a₂ j k x)
          (fun i j k => surfaceDevelopingDualDerivative Φ i (a₂ j k) x) (fun j => ℓ j x)
        ∀ (ha : ∀ j k, ContMDiff HS IR ∞ (a₂ j k)) (hb : ∀ j, ContMDiff HS IR ∞ (b₁ j))
          (hd : ContMDiff HS IR ∞ d),
        let P_D := surfaceDevelopingTransposeEnd c hc hCover Φ hΦ hΦI hDInt a₂ b₁ d ha hb hd
        ∀ (R : ChartSobolevGraph Ω 2 L →L[ℝ] ChartSobolevGraph windows.V 4 Vread)
          (err : ChartSobolevGraph Ω 2 L) (C_R C_E K_N radius A₀ H₀ : ℝ),
          0 ≤ C_R → 0 ≤ K_N → h^2 ≤ radius →
          (∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R/h) * normalizedSurfaceGraphNorm h f) →
          (∀ f (t : SurfaceCompactSmoothTests (D : Set M)),
            ⟪developingNestedSubdomainLpRestrictionL μ windows.subset (R f).val.1,
              developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • P_D t))⟫_ℝ =
            ⟪f.val.1,developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t)⟫_ℝ) →
          normalizedSurfaceGraphNorm h err ≤ C_E * h^4 →
          (∀ i, (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
            wolffAdaptedPzeroRead p h C J₀ ((Q i).W.curry h) (Q i).Γ (F i).symm (Xloc i)) →
          FullDiscSharedEstimate p A₀ H₀ m radius K_N →
          (∀ i, ∀ Cdisc : WolffAffineRemainderCover (windows.V i) h (↥(↑(windows.centers i) : Set E)),
            (∀ k, Cdisc.rescaled k = discHalfDiscModel 0 2 false) → Cdisc.overlap ≤ m →
            Nonempty (FullDiscRemainderChartData (U := windows.V i) (h := h) H₀ A₀ m
              (↥(↑(windows.centers i) : Set E)) (a ∘ (g i).symm) adaptedCoordinateFrame
              (fun k => P k ∘ (g i).symm) (fun k => Wgt k ∘ (g i).symm) (q ∘ (g i).symm))) →
          C_R * (C_E + Real.sqrt 2 * K_N) * h ≤ 1 →
          2 * C_R * (Real.sqrt 2 * K_N) * h < 1 →
          C_forward * (protectedCorrectionJetConstant m * (C_R * (C_E + Real.sqrt 2 * K_N) * h^3)) < 1/2 →
          ∃ u : M → ℝ, ContMDiffOn HS IR 1 u D ∧
            (∀ i (f : 𝓓(Ω i, ℝ)), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
              (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ ((g i).symm x))
                ((X ((g i).symm x))⁻¹ᵀ * (X ((g i).symm x))⁻¹))
                (WithLp.ofLp (gradient (u ∘ (g i).symm) x))))) = 0) ∧
            ∃ V' : Opens M, V' ≤ D ∧ (∀ x, j x ∈ V') ∧ ContMDiffOn HS IR ∞ u V' ∧
              ∀ x ∈ V', mfderiv HS IR u x ≠ 0) := by
  intro Φ u₀ C X Xloc a P Wgt q L Vread hΦ hΦI hg hu₀ hOverlap a₂ ℓ b₁ d ha hb hd P_D
    R err C_R C_E K_N radius A₀ H₀ hCR hKN hRadius hR hTest hErr hReadErr hEstimate hData hSelf hContr hGap
  have hL (f : Lp ℝ 2 (developingSubdomainMeasure μ D)) (i : ι) :
      (L i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (f : D → ℝ) ∘ A.read i := by
    change (developingSubdomainChartRead μ D (developingAmbientChartReadL μ D A) i f : E → ℝ) =ᵐ[_] _
    rw [developingSubdomainChartRead_ambient]
    exact developingAtlasChartReadL_ae A f i
  let solved := windows.physicalChartCorrectionAtWavelength hL err R P_D hTest hKN hEstimate
    a P Wgt q hData hh hOne hRadius hCR hR hErr hSelf hContr
  let corr := solved.choose
  let rem := solved.choose_spec.choose
  let hSolved := solved.choose_spec.choose_spec
  let hN := hSolved.2.1
  let hTest' := hSolved.2.2.1
  let jets (i : ι) := (hSolved.2.2.2 i).choose
  have hDisp (i : ι) (x : closure (Ω i : Set E)) :
      ‖(jets i).scaledDisplacement x‖ ≤
        protectedCorrectionJetConstant m * (C_R * (C_E + Real.sqrt 2 * K_N) * h^3) :=
    (hSolved.2.2.2 i).choose_spec x
  have hWindow (i : ι) : (Ω i : Set E) ⊆ F i '' K i := (hΩ i).trans (image_mono (hOK i))
  have hInvCore (i : ι) (z : E) (hz : z ∈ Ω i) : (F i).symm z ∈ O i := by
    obtain ⟨y,hy,rfl⟩ := hΩ i hz
    rwa [(F i).symm_apply_apply]
  have hAnn' (i : ι) (z : E) (hz : z ∈ Ω i) :
      (1/4 : ℝ) < ‖adaptedRelativeProfileCovector hp ((Q i).B.curry h)
          ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j)
          (h,(F i).symm z,(F i).symm z 1/h)‖ :=
    (by norm_num : (1/4 : ℝ) < 1/2).trans_le (hAnn i _ (hOK i (hInvCore i z hz)))
  let hWeak := prepared_fixedR_subdomain_physical_weak_equation_of_intrinsicRemainder hh Q c hc hCover
    κ hκ hκI he hKT g F hInverse hF hFS hInv O hOK hOT hDet hJ₀ Jprincipal hJ hRad
    (by norm_num : (0 : ℝ) < 1/4) hJAnn hγ hγpos D A hΩ
    (fun i z hz => hRead i z hz) hPatch hgInt hDInt hBranch L hL corr err rem jets
    hΦ hΦI hg hAnn' hReadErr hN ha hb hd hTest'
  let g' (i : ι) := developingWindowBranch (g i) (Ω i)
  have hg' (i : ι) : EqOn (g' i) Φ (g' i).source := by
    intro x hx
    change g i x = Φ x
    have hTarget := (hΩ i).trans (hOT i)
    have hx' : x ∈ (g i).symm '' (Ω i : Set E) := developingWindowBranch_source _ _ hTarget ▸ hx
    exact hg i (((image_mono hTarget).trans (g i).symm.mapsTo.image_subset) hx')
  let bg (i : ι) := wolffDevelopedProfileFunction h ((Q i).W.curry h) ∘ (F i).symm
  have hBgData (i : ι) (z : E) (hz : z ∈ Ω i) :
      u₀ (A.read i z) = bg i z ∧ γ (A.read i z) = (Q i).Γ ((F i).symm z) ∧
      X ((g i).symm z) = Xloc i z := by
    let read := (Q i).fixedR_background_read hh κ hκ hκI (he i) (hKT i) (g i) (F i)
      (hInverse i) (hF i) (hFS i) (hInv i) (O i) (hOK i) (hOT i) (hDet i) hJ₀ (hRad i) (hΩ i) hΦ (hg i)
    exact ⟨(congrArg u₀ (hRead i z hz)).trans (read.1 z hz).1,
      (congrArg γ (hRead i z hz)).trans (read.1 z hz).2.1,(read.1 z hz).2.2.1⟩
  have hBg (i : ι) (z : E) (hz : z ∈ Ω i) :
      u₀ (A.read i z) = bg i z ∧ γ (A.read i z) = (Q i).Γ ((F i).symm z) :=
    ⟨(hBgData i z hz).1,(hBgData i z hz).2.1⟩
  have hDet' (i : ι) (z : E) (hz : z ∈ Ω i) := hDet i _ (hInvCore i z hz)
  let smooth := exists_preparedSmoothCorrection (hp := hp) hh Q F hF hFS hInv hK hC hForward hAnn μ hD
    Φ hΦ hΦI g' hg' hDom A hPatch (fun i z hz => hRead i z hz) hOverlap hWindow hDet'
    corr jets hDisp hGap u₀ ((hu₀.of_le (by simp)).contMDiffOn) j hj hjImm hjD hBg hWeak
  refine ⟨smooth.choose,smooth.choose_spec.1,?_,smooth.choose_spec.2.2⟩
  intro i f
  let u := smooth.choose
  let v := correctedChartFunction (jets i) (u₀ ∘ (g i).symm)
  have hEq : EqOn (u ∘ (g i).symm) v (Ω i) := by
    intro z hz
    have hSame : u₀ ((g i).symm z) = bg i z := (congrArg u₀ (hRead i z hz)).symm.trans (hBg i z hz).1
    have hChart : u (A.read i z) = correctedChartFunction (jets i) (bg i) z :=
      smooth.choose_spec.2.1 i z hz
    calc
      u ((g i).symm z) = u (A.read i z) := (congrArg u (hRead i z hz)).symm
      _ = correctedChartFunction (jets i) (bg i) z := hChart
      _ = v z := by simp only [v, correctedChartFunction, Function.comp_apply, hSame]
  apply (integral_congr_ae ?_).trans (hWeak i f)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (Ω i).isOpen.measurableSet] with z hz
  have hGrad : gradient (u ∘ (g i).symm) z = gradient v z :=
    (hEq.eventuallyEq_of_mem ((Ω i).isOpen.mem_nhds hz)).gradient_eq
  have hMatrix := congrArg
    (fun T : Mat₂ => weightedPChartMatrix p (γ ((g i).symm z)) (T⁻¹ᵀ * T⁻¹))
    (hBgData i z hz).2.2
  exact congrArg (fun w : Covector => fderiv ℝ (f : E → ℝ) z (WithLp.toLp 2 w))
    (congrArg₂ (pChartFlux p) hMatrix (congrArg (WithLp.ofLp (p := 2)) hGrad))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_solvePreparedWindow
