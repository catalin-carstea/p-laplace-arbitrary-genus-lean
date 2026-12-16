import WolffPreparedSheetBackgroundRead
import WolffOneChartPhysicalCore
import WolffActualSubdomainSheetLinearTestData
import WolffDevelopingWindowAtlas

noncomputable section

open Filter Function Matrix Set MeasureTheory Topology TopologicalSpace TauCeti
open scoped ENNReal ContDiff Matrix Gradient InnerProductSpace Distributions Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "H" => EuclideanHalfSpace 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem posDef_inverse_chartMetric (C : Mat₂) (hC : 0 < C.det) :
    (C⁻¹ᵀ * C⁻¹).PosDef := by
  have hU : IsUnit C⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hC.ne'))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.conjTranspose_mul_self C⁻¹ (Matrix.mulVec_injective_of_isUnit hU))

/-- The physical chart weak equation is unchanged where the background and
conductivity have the same values on the open test window. -/
private theorem wolff_chart_weak_congr
    {U : Opens E} {p h : ℝ} {r : ChartH U 4} (jet : PhysicalClosedH4Jet U h r)
    {v u γ' γ : E → ℝ} (hu : EqOn v u U) (hγ : EqOn γ' γ U) (metric : E → Mat₂)
    (hWeak : ∀ f : 𝓓(U, ℝ), (∫ x in (U : Set E), fderiv ℝ (f : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ x) (metric x))
        (WithLp.ofLp (gradient (correctedChartFunction jet u) x))))) = 0) :
    ∀ f : 𝓓(U, ℝ), (∫ x in (U : Set E), fderiv ℝ (f : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ' x) (metric x))
        (WithLp.ofLp (gradient (correctedChartFunction jet v) x))))) = 0 := by
  have hSame : EqOn (correctedChartFunction jet v) (correctedChartFunction jet u) U := by
    intro x hx
    simp only [correctedChartFunction, hu hx]
  intro f
  have hAE :
      (fun x => fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ' x) (metric x))
          (WithLp.ofLp (gradient (correctedChartFunction jet v) x))))) =ᵐ[
        (volume : Measure E).restrict U]
      (fun x => fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ x) (metric x))
          (WithLp.ofLp (gradient (correctedChartFunction jet u) x))))) := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [(hSame.eventuallyEq_of_mem (U.isOpen.mem_nhds hx)).gradient_eq, hγ hx]
  exact (integral_congr_ae hAE).trans (hWeak f)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The actual physical weak equation on a single moving window for
one fixed H⁴ correction, with the prepared background forcing and the
literal intrinsic linear transpose. The raw and principal cutoffs may differ. -/
theorem PreparedProfileData.fixedR_subdomain_physical_weak_equation
    {M P₀ ι ν : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {slow : M → P₀} {γM : M → ℝ} {J : E → E} {b θ : ℝ × P₀ → ℝ}
    {V : ℝ × (ℝ × (P₀ × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K slow γM J b θ V N)
    (c : ν → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas H M) (hcover : (⋃ j, (c j).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : EqOn e κ e.source) (hKT : K ⊆ e.target)
    (g : OpenPartialHomeomorph M E) (F : E ≃ₜ E)
    (hInverse : (g.symm : E → M) = e.symm ∘ F.symm)
    (Fmod : (F : E → E) = euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h))
    (hFS : ContDiff ℝ ∞ (F : E → E)) (hInvS : ContDiff ℝ ∞ (F.symm : E → E))
    (O : Opens E) (hOK : (O : Set E) ⊆ K) (hOT : F '' (O : Set E) ⊆ g.target)
    (hDet : ∀ q ∈ O, 0 < (fderiv ℝ (F : E → E) q).det)
    (hJ : ContDiff ℝ ∞ J) (Jprincipal : E → E) (_hJprincipal : ContDiff ℝ ∞ Jprincipal)
    (hRad : ∀ q ∈ K, J =ᶠ[𝓝 (wolffDevelopedProfileCovector h (Q.W.curry h)
      (wolffDevelopedFastGraph h q))] radialPFlux p)
    {ρ : ℝ} (hρ : 0 < ρ) (hJAnn : ∀ v : E, ρ < ‖v‖ → Jprincipal =ᶠ[𝓝 v] radialPFlux p)
    (hγM : ContMDiff HS IR ∞ γM) (hγMpos : ∀ x, 0 < γM x)
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {Ω : ι → Opens E}
    (D : Opens M) (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω) (i : ι)
    (hΩ : (Ω i : Set E) ⊆ F '' (O : Set E))
    (hRead : EqOn (Subtype.val ∘ A.read i) g.symm (Ω i))
    (hPatch : A.patch i = Subtype.val ⁻¹' (developingWindowBranch g (Ω i)).source)
    (hgInt : g.source ⊆ (HS).interior M)
    (hD : (D : Set M) ⊆ (HS).interior M)
    (hBranch : (developingWindowBranch g (Ω i)).source ⊆ (D : Set M))
    (L : ∀ j, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω j))
    (hL : ∀ (f : Lp ℝ 2 (developingSubdomainMeasure μ D)) j, (L j f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω j)]
      (f : D → ℝ) ∘ A.read j)
    (corr : ChartSobolevGraph Ω 4 L) (err rem : ChartSobolevGraph Ω 2 L)
    (jet : PhysicalClosedH4Jet (Ω i) h (corr.val.2 i)) :
    let Φ := globalModulatedDeveloping hp h κ (fun y => b (h,slow y)) (fun y => θ (h,slow y))
    let u := ambientApproximateProfile h κ slow V
    let C₀ := Real.sqrt (p-1)
    let β := F.symm
    let C (x : E) := parametricAdaptedJacobian hp Q.B Q.Θ (h,β x,β x 1/h)
    let α (x : E) := adaptedRelativeProfileCovector hp (Q.B.curry h) (Q.Θ.curry h)
      (Q.W.curry h) (fun j _ => chartAxis j) (h,β x,β x 1/h)
    let a₂ (j k : Fin 2) (x : M) := intrinsicPhysicalPrincipal C₀ h Jprincipal κ Φ u x j k
    let ℓ := intrinsicPhysicalLogDerivative Φ γM
    let b₁ := surfaceDevelopingPhysicalDrift Φ p h a₂ ℓ
    let d (x : M) := correctionPhysicalMass p h (fun j k => a₂ j k x)
      (fun l j k => surfaceDevelopingDualDerivative Φ l (a₂ j k) x) (fun j => ℓ j x)
    ∀ (hΦ : ContMDiff HS IE ∞ Φ) (hΦImm : ∀ x, Injective (mfderiv HS IE Φ x)),
      EqOn g Φ g.source →
      (∀ x ∈ Ω i, ρ < ‖α x‖) →
      ((Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        wolffAdaptedPzeroRead p h C₀ J (Q.W.curry h) Q.Γ β C) →
      (∃ w : ChartVector (Ω i) 3,
        (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
          physicalWeightedFluxDifference h p α adaptedCoordinateFrame (wolffCoframeTranspose C)
            (wolffPiolaWeight C (Q.Γ ∘ β)) (corr.val.2 i) 0 j) ∧
        (Wkp.value 2 (rem.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
          physicalAfterFlux h p adaptedCoordinateFrame (fun x => (C₀ * (Q.Γ ∘ β) x)⁻¹) w) →
      ∀ (ha₂ : ∀ j k, ContMDiff HS IR ∞ (a₂ j k))
        (hb₁ : ∀ j, ContMDiff HS IR ∞ (b₁ j)) (hd : ContMDiff HS IR ∞ d),
      let T := SurfaceCompactSmoothTests D
      let Ψ := surfaceDevelopingTransposeEnd c hc hcover Φ hΦ hΦImm hD a₂ b₁ d ha₂ hb₁ hd
      (∀ t : T, ⟪corr.val.1, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • Ψ t))⟫_ℝ +
        ⟪err.val.1, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t)⟫_ℝ +
        ⟪rem.val.1, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t)⟫_ℝ = 0) →
      ∀ f : 𝓓(Ω i, ℝ), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γM (g.symm x))
          ((C x)⁻¹ᵀ * (C x)⁻¹)) (WithLp.ofLp (gradient (correctedChartFunction jet
            (u ∘ g.symm)) x))))) = 0 := by
  intro Φ u C₀ β C α a₂ ℓ b₁ d hΦ hΦImm hg hAnn hErr hN ha₂ hb₁ hd T Ψ hTest
  let v₀ := wolffDevelopedProfileFunction h (Q.W.curry h) ∘ β
  let γ := Q.Γ ∘ β
  let metric := fun x => (C x)⁻¹ᵀ * (C x)⁻¹
  let Ptranspose := fun x : closure (Ω i : Set E) =>
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (C x)ᵀ
  have hTrans (x : closure (Ω i : Set E)) (z : E) :
      WithLp.ofLp (Ptranspose x z) = (C x)ᵀ *ᵥ WithLp.ofLp z :=
    Matrix.ofLp_toEuclideanCLM (C x)ᵀ z
  have hC₀ : 0 < C₀ := Real.sqrt_pos.2 (sub_pos.mpr hp)
  have hΩg : (Ω i : Set E) ⊆ g.target := hΩ.trans hOT
  have hSource : (developingWindowBranch g (Ω i)).source = g.symm '' (Ω i : Set E) :=
    developingWindowBranch_source g (Ω i) hΩg
  have hOD : g.symm '' (Ω i : Set E) ⊆ (D : Set M) := hSource ▸ hBranch
  have hPatch' : A.patch i = Subtype.val ⁻¹' (g.symm '' (Ω i : Set E)) := by
    rw [hPatch,hSource]
  let hBackground :=
    Q.fixedR_background_read hh κ hκ hκImm he hKT g F hInverse Fmod hFS hInvS
      O hOK hOT hDet hJ hRad (U := Ω i) hΩ hΦ hg
  let hModel := hBackground.1
  let hv₀ := hBackground.2.1
  let hGrad := hBackground.2.2.1
  let hDet' := hBackground.2.2.2.1
  let hBg := hBackground.2.2.2.2.1
  let hForcing := hBackground.2.2.2.2.2
  have hGrad' (x : closure (Ω i : Set E)) :
      (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (gradient v₀ x) = α x := by
    calc
      _ = (h * Real.exp (-(x : E) 0 / h)) •
          WithLp.toLp 2 ((C x)ᵀ *ᵥ WithLp.ofLp (gradient v₀ x)) := by
        rw [← hTrans x (gradient v₀ x)]
      _ = α x := by
        simp only [neg_div]
        exact (hGrad x).symm
  have hγs : ContDiffOn ℝ ∞ γ (Ω i) := (Q.smooth_Γ.comp hInvS).contDiffOn
  have hγp (x : E) (_ : x ∈ Ω i) : 0 < γ x := Q.positive_Γ (β x)
  have hPrincipal (x : E) (hx : x ∈ Ω i) :
      (fun j k => a₂ j k (g.symm x)) = (C₀ * (C x).det)⁻¹ •
      (C x * euclideanJacobian (fderiv ℝ (radialPFlux p) (α x)) * (C x)ᵀ) := by
    change intrinsicPhysicalPrincipal C₀ h Jprincipal κ Φ u (g.symm x) = _
    exact intrinsicPhysicalPrincipal_eq_read p C₀ h ρ hρ Jprincipal hJAnn κ Φ u
      (C x) (α x) (hModel x hx).2.2.1 (hModel x hx).2.2.2 (hAnn x hx)
  have hΓread : EqOn γ (γM ∘ g.symm) (Ω i) := fun x hx => (hModel x hx).2.1.symm
  let w := hN.choose
  let hw := hN.choose_spec.1
  let hv := hN.choose_spec.2
  have hn₀ : (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      fun x => wolffAdaptedNormalization p h C₀ γ x *
        coordinateDivergence (wolffAdaptedBackgroundFlux p h γ C α) x :=
    hErr.trans (hForcing.eventuallyEq_of_mem
      (ae_restrict_mem (Ω i).isOpen.measurableSet))
  let hLinear :=
    exists_wolffActualSubdomainSheet_linearTestData D A i c hc hcover Φ hΦ hΦImm g hg hgInt hΩg hRead hPatch'
      hD hOD hp hh hC₀ γM hγM hγMpos γ hγs hΓread C α hDet'
      (fun x hx => norm_pos_iff.mp (hρ.trans (hAnn x hx))) a₂ ha₂ hPrincipal hb₁ hd jet
  let hLin := hLinear.1
  let hn₁ := hLinear.2.1
  let hLift := hLinear.2.2
  let tOf := hLift.choose
  let Tpose := hLift.choose_spec.choose
  let hMeas := hLift.choose_spec.choose_spec.choose
  let hLp := hLift.choose_spec.choose_spec.choose_spec.choose
  let hPair := hLift.choose_spec.choose_spec.choose_spec.choose_spec
  let hφ := hPair.1
  let hψ := hPair.2.1
  let hTranspose := hPair.2.2
  let D₁ := wolffAdaptedLinearFluxDivergenceDensity p h γ C α (corr.val.2 i)
  let n₁ := fun x => wolffAdaptedNormalization p h C₀ γ x * D₁ x
  have hLocal : ∀ f : 𝓓(Ω i, ℝ), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ x) (metric x))
        (WithLp.ofLp (gradient (correctedChartFunction jet v₀) x))))) = 0 :=
    developingGraph_chart_physical_weak_equation_of_localRead A hL corr err rem
    hp hh hC₀ (fun t => developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t))
    (fun t => developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • Ψ t))) hTest i jet
    v₀ (fun x _ => hv₀.differentiable (by simp) x) γ hγs hγp C metric α w hw hv
    Ptranspose hTrans hGrad'
    (fun x hx => (hasFDerivAt_radialPFlux_ne_zero p (norm_pos_iff.mp (hρ.trans (hAnn x hx)))).differentiableAt)
    hDet' (fun _ _ => rfl) (fun x hx => posDef_inverse_chartMetric (C x) (hDet' x hx))
    n₁ D₁ (hBg.of_le (by simp)) hn₀ hLin hn₁ tOf Tpose hMeas hLp hφ hψ hTranspose
  exact wolff_chart_weak_congr jet (v := u ∘ g.symm) (u := v₀)
    (γ' := fun x => γM (g.symm x)) (γ := γ)
    (fun x hx => (hModel x hx).1) (fun x hx => (hModel x hx).2.1) metric hLocal

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.fixedR_subdomain_physical_weak_equation
