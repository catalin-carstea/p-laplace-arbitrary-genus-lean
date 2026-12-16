import SurfaceInverseUniquenessC1Core
import SurfaceDensitySplitting

/-!
# Step B5 split: conformal recovery and fixed conformal factor

Write a smooth conductivity density as `C = σ • N` with `σ = √det C` and
`N = normalizedDensity C` of determinant one (`SurfaceConductivityDensity.splitting`).

* `ConformalRecoveryPremise` (B5a) : equal boundary currents give a smooth
  boundary-fixing diffeomorphism pulling the conformal structure `N₂` back to `N₁`.
* `FixedConformalFactorPremise` (B5b) : equal boundary currents together with
  equal conformal structures give equal densities.

The composition also uses two bridge premises.

* `PulledBackDensityPremise` : a smooth density can be pulled back along a smooth
  diffeomorphism to a smooth density.
* `BoundaryCurrentsPullbackInvariance` : replacing `C₂` by its pullback along a
  boundary-fixing diffeomorphism preserves `SameBoundaryCurrents C₁ ·`.

`henkinSantacesariaCorePremise_of_split` shows that the four premises give the
smooth core premise, hence the `C¹` core premise.
-/

open Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- `Φ` preserves orientation and pulls the conformal structure of `C₂` back to that
of `C₁`: the normalized readings obey the density law of `PullbackEq`. -/
def SurfaceConductivityDensity.ConformalPullbackEq (c : ι → RelativelyCompactSurfaceChart M)
    (Φ : M → M) (C₁ C₂ : SurfaceConductivityDensity c) : Prop :=
  ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
    0 < (surfaceMapJacobian c Φ i j x).det ∧
    normalizedDensity (C₂.coeff j ((c j).coordinates (Φ x))) =
      (surfaceMapJacobian c Φ i j x).det⁻¹ •
        (surfaceMapJacobian c Φ i j x * normalizedDensity (C₁.coeff i ((c i).coordinates x)) *
          (surfaceMapJacobian c Φ i j x)ᵀ)

variable {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- A full pullback identity gives the conformal one. -/
theorem SurfaceConductivityDensity.PullbackEq.conformal {Φ : M → M}
    {C₁ C₂ : SurfaceConductivityDensity c} (h : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) :
    SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂ := by
  intro i j x hx hΦx hint
  obtain ⟨hJ, heq⟩ := h i j x hx hΦx hint
  refine ⟨hJ, ?_⟩
  rw [heq]
  exact normalizedDensity_change_coordinates hJ

/-- Cancel a positive-determinant congruence `A ↦ (det J)⁻¹ • J A Jᵀ`. -/
theorem density_congr_cancel {J A B : Mat₂} (hJ : 0 < J.det)
    (h : J.det⁻¹ • (J * A * Jᵀ) = J.det⁻¹ • (J * B * Jᵀ)) : A = B := by
  have h' : J * A * Jᵀ = J * B * Jᵀ :=
    smul_right_injective _ (inv_ne_zero hJ.ne') h
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.ne'
  have huT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have h'' := congrArg (fun X => J⁻¹ * X * Jᵀ⁻¹) h'
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul J hu, Matrix.one_mul] at h''
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Jᵀ huT, Matrix.mul_one] using h''

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **Premise B5a (conformal recovery).** Equal boundary currents of two smooth
densities give a smooth boundary-fixing diffeomorphism `Φ` with `Φ^* N₂ = N₁`.
The map is asked to be smooth: a conformal map between smooth conformal
structures is smooth. -/
def ConformalRecoveryPremise [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameBoundaryCurrents hc horient C₁ C₂ →
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂

/-- **Premise B5b (fixed conformal factor).** If two smooth densities have the same
boundary currents and the same conformal structure, `N₁ = N₂`, then the conductivity
factors agree, so `C₁ = C₂`. Both the hypothesis and the conclusion are read at
interior points of the chart sources, as in `PullbackEq`; by continuity of the
readings this is the same as agreement on the closed chart cores. -/
def FixedConformalFactorPremise [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameBoundaryCurrents hc horient C₁ C₂ →
    (∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) →
    ∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      C₁.coeff i ((c i).coordinates x) = C₂.coeff i ((c i).coordinates x)

omit hc horient in
/-- **Bridge premise (geometric).** A smooth density pulls back along a smooth
diffeomorphism to a smooth density `Φ^* C`. -/
def PulledBackDensityPremise (c : ι → RelativelyCompactSurfaceChart M) : Prop :=
  ∀ (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (C : SurfaceConductivityDensity c), C.IsSmooth c →
    ∃ C' : SurfaceConductivityDensity c, C'.IsSmooth c ∧
      SurfaceConductivityDensity.PullbackEq c Φ C' C

/-- **Bridge premise (analytic).** Boundary currents are invariant under pulling
back by a boundary-fixing diffeomorphism: if `Φ^* C₂ = C₂'`, then
`SameBoundaryCurrents C₁ C₂` gives `SameBoundaryCurrents C₁ C₂'`. -/
def BoundaryCurrentsPullbackInvariance [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ →
  ∀ (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M), (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) →
  ∀ C₁ C₂ C₂' : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c → C₂'.IsSmooth c →
    SurfaceConductivityDensity.PullbackEq c Φ C₂' C₂ →
    SameBoundaryCurrents hc horient C₁ C₂ → SameBoundaryCurrents hc horient C₁ C₂'

/-- B5a is a consequence of the original core premise, so the split asks for no more
than the core premise in its first stage. -/
theorem conformalRecoveryPremise_of_core [CompactSpace M] [ConnectedSpace M]
    (core : HenkinSantacesariaCorePremise hc horient) :
    ConformalRecoveryPremise hc horient := by
  intro hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨Φ, hfix, hpull⟩ := core hinner hbd C₁ C₂ h₁ h₂ hcur
  exact ⟨Φ, hfix, hpull.conformal⟩

/-- The last step of the composition: once `Φ^* N₂ = N₁` and `Φ^* C₂ = C₂'` with
`SameBoundaryCurrents C₁ C₂'`, premise B5b gives `Φ^* C₂ = C₁`. -/
theorem pullbackEq_of_conformal_of_currents [CompactSpace M] [ConnectedSpace M]
    (hb : FixedConformalFactorPremise hc horient)
    (hinner : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {Φ : M → M} {C₁ C₂ C₂' : SurfaceConductivityDensity c} (h₁ : C₁.IsSmooth c)
    (h₂' : C₂'.IsSmooth c) (hconf : SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂)
    (hpull' : SurfaceConductivityDensity.PullbackEq c Φ C₂' C₂)
    (hcur' : SameBoundaryCurrents hc horient C₁ C₂') :
    SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ := by
  have hN : ∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂'.coeff i ((c i).coordinates x)) := by
    intro i x hx hint
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hinner ▸ mem_univ (Φ x))
    have hΦx : Φ x ∈ (c j).source := (c j).innerSource_subset_source hj
    obtain ⟨hJ, e₁⟩ := hconf i j x hx hΦx hint
    obtain ⟨-, e₂⟩ := hpull'.conformal i j x hx hΦx hint
    exact density_congr_cancel hJ (e₁.symm.trans e₂)
  have hEq := hb hinner hbd C₁ C₂' h₁ h₂' hcur' hN
  intro i j x hx hΦx hint
  rw [hEq i x hx hint]
  exact hpull' i j x hx hΦx hint

/-- **Composition.** The conformal recovery and fixed conformal factor premises,
with the two bridge premises, give the smooth core premise. -/
theorem henkinSantacesariaCorePremise_of_split [CompactSpace M] [ConnectedSpace M]
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (hpb : PulledBackDensityPremise c) (hinv : BoundaryCurrentsPullbackInvariance hc horient) :
    HenkinSantacesariaCorePremise hc horient := by
  intro hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨Φ, hfix, hconf⟩ := ha hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨C₂', h₂', hpull'⟩ := hpb Φ C₂ h₂
  have hcur' := hinv hinner Φ hfix C₁ C₂ C₂' h₁ h₂ h₂' hpull' hcur
  exact ⟨Φ, hfix,
    pullbackEq_of_conformal_of_currents hc horient hb hinner hbd h₁ h₂' hconf hpull' hcur'⟩

/-- A smooth diffeomorphism viewed as a `C¹` diffeomorphism. -/
def smoothDiffeomorphToC1 (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) : M ≃ₘ^1⟮𝓡∂ 2, 𝓡∂ 2⟯ M where
  toEquiv := Φ.toEquiv
  contMDiff_toFun := Φ.contMDiff.of_le (by exact_mod_cast le_top)
  contMDiff_invFun := Φ.symm.contMDiff.of_le (by exact_mod_cast le_top)

/-- **Composition, `C¹` form.** The split premises give
`HenkinSantacesariaC1CorePremise`. -/
theorem c1CorePremise_of_split [CompactSpace M] [ConnectedSpace M]
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (hpb : PulledBackDensityPremise c) (hinv : BoundaryCurrentsPullbackInvariance hc horient) :
    HenkinSantacesariaC1CorePremise hc horient := by
  intro hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨Φ, hfix, hpull⟩ :=
    henkinSantacesariaCorePremise_of_split hc horient ha hb hpb hinv hinner hbd C₁ C₂ h₁ h₂ hcur
  exact ⟨smoothDiffeomorphToC1 Φ, hfix, hpull⟩

section WeakDN

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable [CompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Equal weak DN maps compose: `Λ(C₁) = Λ(C₂)` and `Λ(C₃) = Λ(C₂)` give
`Λ(C₁) = Λ(C₃)`. The response of `C₂` is unique by `weakDN_response_eq_flux`. -/
theorem sameWeakLinearDN_trans_symm (g : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    {C₁ C₂ C₃ : SurfaceConductivityDensity c}
    (h₁₂ : SameWeakLinearDN hc horient C₁ C₂) (h₃₂ : SameWeakLinearDN hc horient C₃ C₂) :
    SameWeakLinearDN hc horient C₁ C₃ := by
  obtain ⟨ρ, hρ, H₁, H₂, Λ, hH₁, hH₂, hΛ₁, hΛ₂⟩ := h₁₂
  obtain ⟨θ, hθ, H₃, H₂', Λ', hH₃, hH₂', hΛ₃, hΛ₂'⟩ := h₃₂
  refine ⟨ρ, hρ, H₁, H₃, Λ, hH₁, hH₃, hΛ₁, fun f w => ?_⟩
  have hharm : ∀ w, surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞))
      (by norm_num) ENNReal.ofNat_ne_top w = 0 →
      surfaceDensityFlux hc horient C₂ θ (H₂' f).val w.val = 0 := by
    intro w hw
    rw [← hΛ₂', hw, map_zero]
  have hresp := weakDN_response_eq_flux hc horient g hcover root hroot C₂ ρ θ hρ hθ H₂ Λ hH₂ hΛ₂
    (H₂' f) hharm w
  rw [hH₂'] at hresp
  rw [hresp, ← hΛ₂', hΛ₃]
  exact surfaceDensityFlux_partition_independent hc horient C₃ g θ ρ hθ hρ _ _

/-- **Theorem A.1, inverse direction, from the split premises.** The analytic
bridge premise is not needed here: B1 (`sameBoundaryCurrents_of_weakDN`), the
converse direction (`theorem_A1_converse`) and transitivity of weak DN equality
replace it. -/
theorem theorem_A1_inverse_of_split
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (hpb : PulledBackDensityPremise c)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ := by
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  have hcur := sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂ hDN
  obtain ⟨Φ, hfix, hconf⟩ := ha hcover hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨C₂', h₂', hpull'⟩ := hpb Φ C₂ h₂
  have hDN' := theorem_A1_converse hc horient hcover root hroot C₂' C₂ Φ hfix hpull'
  have hDN'' := sameWeakLinearDN_trans_symm hc horient g hcover root hroot hDN hDN'
  have hcur' := sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂' hDN''
  exact ⟨Φ, hfix,
    pullbackEq_of_conformal_of_currents hc horient hb hcover hbd h₁ h₂' hconf hpull' hcur'⟩

end WeakDN

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfaceConductivityDensity.PullbackEq.conformal
#print axioms PLaplaceGenus.density_congr_cancel
#print axioms PLaplaceGenus.conformalRecoveryPremise_of_core
#print axioms PLaplaceGenus.pullbackEq_of_conformal_of_currents
#print axioms PLaplaceGenus.henkinSantacesariaCorePremise_of_split
#print axioms PLaplaceGenus.c1CorePremise_of_split
#print axioms PLaplaceGenus.sameWeakLinearDN_trans_symm
#print axioms PLaplaceGenus.theorem_A1_inverse_of_split
