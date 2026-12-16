import WolffPreparedFixedRSubdomainPhysical
import WolffDevelopingRemainderAdaptedRead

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

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- One tested correction and its intrinsic rough remainder solve the weighted
weak equation on every literal forcing sheet. -/
theorem prepared_fixedR_subdomain_physical_weak_equation_of_intrinsicRemainder
    {M P₀ ι ν : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : ι → OpenPartialHomeomorph M E} {K : ι → Set E}
    {slow : M → P₀} {γM : M → ℝ} {J : E → E} {b θ : ℝ × P₀ → ℝ}
    {V : ℝ × (ℝ × (P₀ × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) slow γM J b θ V N)
    (c : ν → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas H M) (hcover : (⋃ j, (c j).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : ∀ i, EqOn (e i) κ (e i).source) (hKT : ∀ i, K i ⊆ (e i).target)
    (g : ι → OpenPartialHomeomorph M E) (F : ι → E ≃ₜ E)
    (hInverse : ∀ i, ((g i).symm : E → M) = (e i).symm ∘ (F i).symm)
    (Fmod : ∀ i, (F i : E → E) =
      euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (hFS : ∀ i, ContDiff ℝ ∞ (F i : E → E))
    (hInvS : ∀ i, ContDiff ℝ ∞ ((F i).symm : E → E))
    (O : ι → Opens E) (hOK : ∀ i, (O i : Set E) ⊆ K i)
    (hOT : ∀ i, F i '' (O i : Set E) ⊆ (g i).target)
    (hDet : ∀ i q, q ∈ O i → 0 < (fderiv ℝ (F i : E → E) q).det)
    (hJ : ContDiff ℝ ∞ J) (Jprincipal : E → E) (hJprincipal : ContDiff ℝ ∞ Jprincipal)
    (hRad : ∀ i q, q ∈ K i → J =ᶠ[𝓝 (wolffDevelopedProfileCovector h ((Q i).W.curry h)
      (wolffDevelopedFastGraph h q))] radialPFlux p)
    {ρ : ℝ} (hρ : 0 < ρ) (hJAnn : ∀ v : E, ρ < ‖v‖ → Jprincipal =ᶠ[𝓝 v] radialPFlux p)
    (hγM : ContMDiff HS IR ∞ γM) (hγMpos : ∀ x, 0 < γM x)
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {Ω : ι → Opens E}
    (D : Opens M) (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (hΩ : ∀ i, (Ω i : Set E) ⊆ F i '' (O i : Set E))
    (hRead : ∀ i, EqOn (Subtype.val ∘ A.read i) (g i).symm (Ω i))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (developingWindowBranch (g i) (Ω i)).source)
    (hgInt : ∀ i, (g i).source ⊆ (HS).interior M)
    (hD : (D : Set M) ⊆ (HS).interior M)
    (hBranch : ∀ i, (developingWindowBranch (g i) (Ω i)).source ⊆ (D : Set M))
    (L : ∀ j, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω j))
    (hL : ∀ (f : Lp ℝ 2 (developingSubdomainMeasure μ D)) j, (L j f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω j)]
      (f : D → ℝ) ∘ A.read j)
    (corr : ChartSobolevGraph Ω 4 L) (err rem : ChartSobolevGraph Ω 2 L)
    (jet : ∀ i, PhysicalClosedH4Jet (Ω i) h (corr.val.2 i)) :
    let Φ := globalModulatedDeveloping hp h κ (fun y => b (h,slow y)) (fun y => θ (h,slow y))
    let u := ambientApproximateProfile h κ slow V
    let C₀ := Real.sqrt (p-1)
    let β (i : ι) := (F i).symm
    let C (i : ι) (x : E) := parametricAdaptedJacobian hp (Q i).B (Q i).Θ
      (h,β i x,β i x 1/h)
    let α (i : ι) (x : E) := adaptedRelativeProfileCovector hp ((Q i).B.curry h)
      ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) (h,β i x,β i x 1/h)
    let a (x : D) := intrinsicNormalizedBackground h κ Φ u x.val
    let Cphys (x : D) := intrinsicAdaptedJacobian κ Φ x.val
    let P (k : Fin 2 × Fin 2) (x : D) := (Cphys x)ᵀ k.1 k.2
    let W (k : Fin 2 × Fin 2) (x : D) :=
      (γM x.val * (Cphys x).det⁻¹) * Cphys x k.1 k.2
    let q (x : D) := (C₀ * γM x.val)⁻¹
    let a₂ (j k : Fin 2) (x : M) := intrinsicPhysicalPrincipal C₀ h Jprincipal κ Φ u x j k
    let ℓ := intrinsicPhysicalLogDerivative Φ γM
    let b₁ := surfaceDevelopingPhysicalDrift Φ p h a₂ ℓ
    let d (x : M) := correctionPhysicalMass p h (fun j k => a₂ j k x)
      (fun l j k => surfaceDevelopingDualDerivative Φ l (a₂ j k) x) (fun j => ℓ j x)
    ∀ (hΦ : ContMDiff HS IE ∞ Φ) (hΦImm : ∀ x, Injective (mfderiv HS IE Φ x)),
      (∀ i, EqOn (g i) Φ (g i).source) →
      (∀ i x, x ∈ Ω i → ρ < ‖α i x‖) →
      (∀ i, (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        wolffAdaptedPzeroRead p h C₀ J ((Q i).W.curry h) (Q i).Γ (β i) (C i)) →
      DevelopingRemainderRead A p h a (fun k _ => adaptedCoordinateFrame k 0) P W q corr 0 rem →
      ∀ (ha₂ : ∀ j k, ContMDiff HS IR ∞ (a₂ j k))
        (hb₁ : ∀ j, ContMDiff HS IR ∞ (b₁ j)) (hd : ContMDiff HS IR ∞ d),
      let T := SurfaceCompactSmoothTests D
      let Ψ := surfaceDevelopingTransposeEnd c hc hcover Φ hΦ hΦImm hD a₂ b₁ d ha₂ hb₁ hd
      (∀ t : T, ⟪corr.val.1, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • Ψ t))⟫_ℝ +
        ⟪err.val.1, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t)⟫_ℝ +
        ⟪rem.val.1, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t)⟫_ℝ = 0) →
      ∀ i (f : 𝓓(Ω i, ℝ)), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γM ((g i).symm x))
          ((C i x)⁻¹ᵀ * (C i x)⁻¹)) (WithLp.ofLp (gradient (correctedChartFunction (jet i)
            (u ∘ (g i).symm)) x))))) = 0 := by
  intro Φ u C₀ β C α a Cphys P W q a₂ ℓ b₁ d hΦ hΦImm hg hAnn hErr hN ha₂ hb₁ hd T Ψ hTest i
  let γ := (Q i).Γ ∘ β i
  let hBackground := (Q i).fixedR_background_read hh κ hκ hκImm (he i) (hKT i) (g i) (F i)
    (hInverse i) (Fmod i) (hFS i) (hInvS i) (O i) (hOK i) (hOT i) (hDet i) hJ (hRad i)
    (U := Ω i) (hΩ i) hΦ (hg i)
  let hModel := hBackground.1
  have hγ (x : E) (hx : x ∈ Ω i) : γM (A.read i x : M) = γ x :=
    (congrArg γM (hRead i hx)).trans (hModel x hx).2.1
  have hC (x : E) (hx : x ∈ Ω i) : Cphys (A.read i x) = C i x :=
    (congrArg (intrinsicAdaptedJacobian κ Φ) (hRead i hx)).trans (hModel x hx).2.2.1
  have ha : EqOn (a ∘ A.read i) (α i) (Ω i) := fun x hx =>
    (congrArg (intrinsicNormalizedBackground h κ Φ u) (hRead i hx)).trans
      (hModel x hx).2.2.2
  have hc' (k : Fin 2 × Fin 2) :
      EqOn ((fun _ : D => adaptedCoordinateFrame k 0) ∘ A.read i)
        (adaptedCoordinateFrame k) (Ω i) := fun _ _ => rfl
  have hP (k : Fin 2 × Fin 2) :
      EqOn (P k ∘ A.read i) (wolffCoframeTranspose (C i) k) (Ω i) := fun x hx =>
    congrArg (fun m : Mat₂ => mᵀ k.1 k.2) (hC x hx)
  have hW (k : Fin 2 × Fin 2) :
      EqOn (W k ∘ A.read i) (wolffPiolaWeight (C i) γ k) (Ω i) := fun x hx =>
    congrArg₂ (fun z (m : Mat₂) => (z * m.det⁻¹) * m k.1 k.2) (hγ x hx) (hC x hx)
  have hq : EqOn (q ∘ A.read i) (fun x => (C₀ * γ x)⁻¹) (Ω i) := fun x hx =>
    congrArg (fun z : ℝ => (C₀ * z)⁻¹) (hγ x hx)
  let hLocal := DevelopingRemainderRead.adapted_readOn hN i (α i) (C i) γ ha hc' hP hW hq
  exact (Q i).fixedR_subdomain_physical_weak_equation hh c hc hcover κ hκ hκImm
    (he i) (hKT i) (g i) (F i) (hInverse i) (Fmod i) (hFS i) (hInvS i) (O i)
    (hOK i) (hOT i) (hDet i) hJ Jprincipal hJprincipal (hRad i) hρ hJAnn hγM hγMpos
    D A i (hΩ i) (hRead i) (hPatch i) (hgInt i) hD (hBranch i) L hL corr err rem (jet i)
    hΦ hΦImm (hg i) (hAnn i) (hErr i) hLocal ha₂ hb₁ hd hTest

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.prepared_fixedR_subdomain_physical_weak_equation_of_intrinsicRemainder
