import WolffPreparedCorrectionWindows
import WolffDistinctTestedCorrection
import WolffPreparedProtectedJets
import WolffNestedDomainRemainderMap

noncomputable section

set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M ι T : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]

/-- The tested fixed point on the larger open graph, its exact restriction
and its closed jets on the original forcing atlas. The displacement
estimate retains the cubic power after restriction. -/
theorem PreparedCorrectionWindows.exists_tested_fixedPoint
    {μ : Measure M} {D G : Opens M} {Ω W : ι → Opens E} {g : ι → OpenPartialHomeomorph M E}
    {A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω} {δ h : ℝ} {N : ℕ}
    (Q : PreparedCorrectionWindows μ D G Ω W g A δ h N)
    {J : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i)}
    {K : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ Q.U) →L[ℝ] ChartValue (Q.V i)}
    (R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph Q.V 4 K)
    (E₀ : ChartSobolevGraph Ω 2 J)
    (nonlinear : ChartSobolevGraph Q.V 4 K → ChartSobolevGraph Ω 2 J)
    (restrict₄ : ChartSobolevGraph Q.V 4 K →L[ℝ] ChartSobolevGraph Ω 4 J)
    (hΩ : ∀ i, Ω i ≤ Q.V i)
    (hRestrict : ∀ r, (restrict₄ r).val.1 = developingNestedSubdomainLpRestrictionL μ Q.subset r.val.1 ∧
      ∀ i, (restrict₄ r).val.2 i = Wkp.restrictL (hΩ i) 4 (r.val.2 i))
    (φ ψ : T → Lp ℝ 2 (developingSubdomainMeasure μ D))
    (hTest : ∀ f t, ⟪developingNestedSubdomainLpRestrictionL μ Q.subset (R f).val.1, ψ t⟫_ℝ =
      ⟪f.val.1, φ t⟫_ℝ)
    {C_R C_E C_N radius : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hRadius : h^2 ≤ radius)
    (hCR : 0 ≤ C_R) (hCN : 0 ≤ C_N)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hE : normalizedSurfaceGraphNorm h E₀ ≤ C_E * h^4)
    (hZero : nonlinear 0 = 0)
    (hN : ∀ r s, normalizedSurfaceGraphNorm h r ≤ radius → normalizedSurfaceGraphNorm h s ≤ radius →
      normalizedSurfaceGraphNorm h (nonlinear r - nonlinear s) ≤ C_N *
        (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) * normalizedSurfaceGraphNorm h (r-s))
    (hSelf : C_R * (C_E + C_N) * h ≤ 1) (hContr : 2 * C_R * C_N * h < 1) :
    let Cjet := protectedCorrectionJetConstant N
    ∃ r : ChartSobolevGraph Q.V 4 K,
      normalizedSurfaceGraphNorm h r ≤ h^2 ∧
      normalizedSurfaceGraphNorm h r ≤ C_R * (C_E+C_N) * h^3 ∧
      (∀ t, ⟪(restrict₄ r).val.1, ψ t⟫_ℝ + ⟪E₀.val.1, φ t⟫_ℝ + ⟪(nonlinear r).val.1, φ t⟫_ℝ = 0) ∧
      ∀ i, ∃ F : PhysicalClosedH4Jet (Ω i) h ((restrict₄ r).val.2 i),
        ∀ x, ‖F.scaledDisplacement x‖ ≤ Cjet * (C_R * (C_E+C_N) * h^3) := by
  intro Cjet
  have hSolved :=
    exists_surfaceGraph_correction_distinct_domains R.toLinearMap nonlinear E₀
      hh hOne hRadius hCR hCN hR hE hZero hN hSelf hContr
  refine Exists.elim hSolved fun r hr => ?_
  have hSmall := hr.1
  have hCubic := hr.2.1
  have hFix : -R (E₀ + nonlinear r) = r := hr.2.2
  refine ⟨r,hSmall,hCubic,?_,?_⟩
  · exact distinctSubdomain_testedOfFixedPoint μ Q.subset R r (restrict₄ r) E₀ (nonlinear r)
      hFix (hRestrict r).1 φ ψ (hTest (E₀ + nonlinear r))
  · intro i
    have hJet := Q.exists_protected_jet hh r (restrict₄ r) i (hΩ i) ((hRestrict r).2 i)
    exact hJet.imp fun F hF x =>
      (hF x).trans (mul_le_mul_of_nonneg_left hCubic (protectedCorrectionJetConstant_nonneg N))

set_option cleanup.letToHave false in
/-- Solve with the exact nested remainder and retain the protected jets
of the same correction on the original forcing domain. -/
theorem PreparedCorrectionWindows.exists_protected_solution_of_pair
    {μ : Measure M} {D G : Opens M} {Ω W : ι → Opens E} {g : ι → OpenPartialHomeomorph M E}
    {A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω} {δ h : ℝ} {N : ℕ}
    (Q : PreparedCorrectionWindows μ D G Ω W g A δ h N)
    {J : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i)}
    {K : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ Q.U) →L[ℝ] ChartValue (Q.V i)}
    (hJ : ∀ f i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (f : D → ℝ) ∘ A.read i)
    (hK : ∀ f i, (K i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Q.V i)]
      (f : Q.U → ℝ) ∘ Q.atlas.read i)
    (R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph Q.V 4 K) (err : ChartSobolevGraph Ω 2 J)
    (φ ψ : T → Lp ℝ 2 (developingSubdomainMeasure μ D))
    (hTest : ∀ f t, ⟪developingNestedSubdomainLpRestrictionL μ Q.subset (R f).val.1, ψ t⟫_ℝ =
      ⟪f.val.1, φ t⟫_ℝ)
    (p : ℝ) (a : Q.U → E) (c P B : (Fin 2 × Fin 2) → Q.U → ℝ) (q : Q.U → ℝ)
    {C_R C_E C_N radius : ℝ}
    (hh : 0 < h) (hOne : h ≤ 1) (hRadius : h^2 ≤ radius)
    (hCR : 0 ≤ C_R) (hCN : 0 ≤ C_N)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hE : normalizedSurfaceGraphNorm h err ≤ C_E * h^4)
    (hPair : ∀ r s : ChartSobolevGraph Q.V 4 K,
      normalizedSurfaceGraphNorm h r ≤ radius → normalizedSurfaceGraphNorm h s ≤ radius →
      ∃ v : ChartSobolevGraph Q.V 2 K, DevelopingRemainderRead Q.atlas p h a c P B q r s v ∧
        normalizedSurfaceGraphNorm h v ≤ C_N *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) * normalizedSurfaceGraphNorm h (r-s))
    (hSelf : C_R * (C_E+C_N) * h ≤ 1) (hContr : 2 * C_R * C_N * h < 1) :
    let Cjet := protectedCorrectionJetConstant N
    let incl (x : D) : Q.U := ⟨x.val,Q.subset x.property⟩
    ∃ (s : ChartSobolevGraph Ω 4 J) (v : ChartSobolevGraph Ω 2 J),
      normalizedSurfaceGraphNorm h s ≤ h^2 ∧
      DevelopingRemainderRead A p h (a ∘ incl) (fun k => c k ∘ incl)
        (fun k => P k ∘ incl) (fun k => B k ∘ incl) (q ∘ incl) s 0 v ∧
      (∀ t, ⟪s.val.1, ψ t⟫_ℝ + ⟪err.val.1, φ t⟫_ℝ + ⟪v.val.1, φ t⟫_ℝ = 0) ∧
      ∀ i, ∃ F : PhysicalClosedH4Jet (Ω i) h (s.val.2 i),
        ∀ x, ‖F.scaledDisplacement x‖ ≤ Cjet * (C_R * (C_E+C_N) * h^3) := by
  intro Cjet incl
  have hΩ (i : ι) : Ω i ≤ Q.V i := subset_closure.trans (Q.inner i)
  have hRead (i : ι) : EqOn (Q.atlas.read i) (incl ∘ A.read i) (Ω i) := fun x hx => Q.nested i x hx
  have hRadius₀ := (sq_nonneg h).trans hRadius
  let R₄ := (exists_nestedSubdomain_graph_restrict μ Q.subset hΩ A Q.atlas hJ hK 4 hRead).choose
  let cert := nestedSubdomain_remainderMap_certificate μ Q.subset hΩ A Q.atlas hJ hK
    p hh hRadius₀ a c P B q hPair hRead
  let hRestrict := cert.1
  let nonlinear := cert.2.choose
  let hNL := cert.2.choose_spec
  let fixed := Q.exists_tested_fixedPoint R err nonlinear R₄ hΩ
    (fun r => ⟨(hRestrict r).1,(hRestrict r).2.1⟩) φ ψ hTest hh hOne hRadius
    hCR hCN hR hE hNL.1 hNL.2.2 hSelf hContr
  let r := fixed.choose
  let hr := fixed.choose_spec
  have hSmall : normalizedSurfaceGraphNorm h r ≤ h^2 := hr.1
  exact ⟨R₄ r,nonlinear r,((hRestrict r).2.2 h hh).trans hSmall,
    hNL.2.1 r (hSmall.trans hRadius),hr.2.2.1,hr.2.2.2⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.exists_tested_fixedPoint

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.exists_protected_solution_of_pair
