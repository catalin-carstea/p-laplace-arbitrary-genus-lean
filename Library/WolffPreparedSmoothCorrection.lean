import WolffPreparedProtectedRead
import WolffPreparedWeightedMetric
import WolffProtectedCorrectionSmooth

noncomputable section

set_option maxHeartbeats 900000
set_option cleanup.letToHave false

open Filter Function Matrix MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Gradient Distributions Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem weightedChartTests_congr_on
    {p : ℝ} {O : Opens E} {A B : E → Mat₂} {u v : E → ℝ}
    (hMatrix : EqOn A B O) (hValue : EqOn u v O)
    (hWeak : ∀ f : 𝓓(O,ℝ), (∫ z in (O : Set E), fderiv ℝ (f : E → ℝ) z
      (WithLp.toLp 2 (pChartFlux p (B z) (WithLp.ofLp (gradient v z))))) = 0) :
    ∀ f : 𝓓(O,ℝ), (∫ z in (O : Set E), fderiv ℝ (f : E → ℝ) z
      (WithLp.toLp 2 (pChartFlux p (A z) (WithLp.ofLp (gradient u z))))) = 0 := by
  intro f
  apply (integral_congr_ae ?_).trans (hWeak f)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) O.isOpen.measurableSet] with z hz
  have hGradient : gradient u z = gradient v z :=
    (hValue.eventuallyEq_of_mem (O.isOpen.mem_nhds hz)).gradient_eq
  exact congrArg₂ (fun (M : Mat₂) (w : E) => fderiv ℝ (f : E → ℝ) z
    (WithLp.toLp 2 (pChartFlux p M (WithLp.ofLp w)))) (hMatrix hz) hGradient

variable {M N ι P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [ChartedSpace H N]

/-- Keep the actual corrected chart scalar while passing from its weak
equations and closed jet bounds to a smooth noncritical neighborhood. -/
theorem exists_preparedSmoothCorrection
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : ι → OpenPartialHomeomorph M E} {K : ι → Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {n : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V n)
    (F : ι → E ≃ₜ E) (hF : ∀ i, (F i : E → E) =
      euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (hFS : ∀ i, ContDiff ℝ ∞ (F i : E → E)) (hInv : ∀ i, ContDiff ℝ ∞ ((F i).symm : E → E))
    (hK : ∀ i, IsCompact (K i)) {C B : ℝ} (hC : 0 ≤ C)
    (hForward : ∀ i q, q ∈ K i → ‖iteratedFDeriv ℝ 1 (F i : E → E) q‖ ≤ C)
    (hAnn : ∀ i q, q ∈ K i → (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp ((Q i).B.curry h)
      ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖)
    (μ : Measure M) {D : Opens M} (hD : Nonempty D)
    (Φ : M → E) (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (g : ι → OpenPartialHomeomorph M E) (hg : ∀ i, EqOn (g i) Φ (g i).source)
    {Ω : ι → Opens E} (hΩ : Ω = fun i => developingBranchDomain ((g i).subtypeRestr hD))
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (g i).source)
    (hRead : ∀ i q, q ∈ Ω i → (A.read i q : M) = (g i).symm q)
    (hOverlap : ∀ i j, (A.overlap i j : Set E) = Φ '' (Subtype.val '' (A.patch i ∩ A.patch j)))
    (hWindow : ∀ i, (Ω i : Set E) ⊆ F i '' K i)
    (hDet : ∀ i z, z ∈ Ω i → 0 < (fderiv ℝ (F i : E → E) ((F i).symm z)).det)
    (r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A))
    (jets : ∀ i, PhysicalClosedH4Jet (Ω i) h (r.val.2 i))
    (hDisp : ∀ i z, ‖(jets i).scaledDisplacement z‖ ≤ B) (hGap : C * B < 1/2)
    (u₀ : M → ℝ) (hu₀ : ContMDiffOn HS IR 1 u₀ D)
    (j : N → M) (hj : ContMDiff HS HS 1 j)
    (hjImm : ∀ x, Injective (mfderiv HS HS j x)) (hjD : ∀ x, j x ∈ D) :
    let β (i : ι) := (F i).symm
    let bg (i : ι) := wolffDevelopedProfileFunction h ((Q i).W.curry h) ∘ β i
    let X (i : ι) (z : E) := parametricAdaptedJacobian hp (Q i).B (Q i).Θ (h,β i z,β i z 1/h)
    let _G (i : ι) (z : E) := weightedPChartMatrix p ((Q i).Γ (β i z)) ((X i z)⁻¹ᵀ * (X i z)⁻¹)
    (∀ i z, z ∈ Ω i → u₀ (A.read i z) = bg i z ∧ γ (A.read i z) = (Q i).Γ (β i z)) →
    (∀ i (f : 𝓓(Ω i, ℝ)), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ ((g i).symm x))
        ((X i x)⁻¹ᵀ * (X i x)⁻¹))
        (WithLp.ofLp (gradient (correctedChartFunction (jets i) (u₀ ∘ (g i).symm)) x))))) = 0) →
    ∃ u : M → ℝ, ContMDiffOn HS IR 1 u D ∧
      (∀ i z, z ∈ Ω i → u (A.read i z) = correctedChartFunction (jets i) (bg i) z) ∧
      ∃ W : Opens M, W ≤ D ∧ (∀ x, j x ∈ W) ∧ ContMDiffOn HS IR ∞ u W ∧
        ∀ x ∈ W, mfderiv HS IR u x ≠ 0 := by
  subst Ω
  dsimp (config := { failIfUnchanged := false, instances := true }) only at r jets
  intro β bg X G hBgRead hWeak
  let Ω (i : ι) := developingBranchDomain ((g i).subtypeRestr hD)
  let ℭ (i : ι) (z : closure (Ω i : Set E)) : E →L[ℝ] E :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (X i z)ᵀ
  let α (i : ι) (z : closure (Ω i : Set E)) :=
    adaptedRelativeProfileCovector hp ((Q i).B.curry h) ((Q i).Θ.curry h)
      ((Q i).W.curry h) (fun j _ => chartAxis j) (h,β i z,β i z 1/h)
  have hBg (i : ι) := (Q i).protected_background_read hh (F i) (hF i) (hInv i) (Ω i : Set E)
    (hWindow i) (hK i) (hForward i) (hAnn i)
  have hG (i : ι) := (Q i).weighted_chart_metric hh (F i) (hF i) (hFS i) (hInv i) (Ω i) (hDet i)
  have hWeak' (i : ι) (f : 𝓓(Ω i, ℝ)) :
      (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (G i x)
          (WithLp.ofLp (gradient (correctedChartFunction (jets i) (bg i)) x))))) = 0 := by
    have hEq : EqOn (correctedChartFunction (jets i) (bg i))
        (correctedChartFunction (jets i) (u₀ ∘ (g i).symm)) (Ω i) := by
      intro x hx
      simp only [correctedChartFunction,Function.comp_apply,← hRead i x hx,(hBgRead i x hx).1]
    let M' (x : E) := weightedPChartMatrix p (γ ((g i).symm x)) ((X i x)⁻¹ᵀ * (X i x)⁻¹)
    have hMatrix : EqOn (G i) M' (Ω i) := by
      intro x hx
      have hWeight : (Q i).Γ (β i x) = γ ((g i).symm x) :=
        (hBgRead i x hx).2.symm.trans (congrArg γ (hRead i x hx))
      exact congrArg (fun weight => weightedPChartMatrix p weight ((X i x)⁻¹ᵀ * (X i x)⁻¹)) hWeight
    exact weightedChartTests_congr_on (p := p) (O := Ω i) (A := G i) (B := M')
      (u := correctedChartFunction (jets i) (bg i))
      (v := correctedChartFunction (jets i) (u₀ ∘ (g i).symm)) hMatrix hEq (hWeak i) f
  have finish := exists_protectedCorrection_smooth (N := N) μ hD Φ hΦ hImm g hg A hPatch hRead hOverlap hh
  -- Match the Sobolev instances after beta-reducing the concrete window family.
  dsimp (config := { failIfUnchanged := false, instances := true }) only at finish
  exact finish r jets u₀ hu₀ bg (fun i z hz => (hBgRead i z hz).1)
    (fun i => ((hBg i).1.of_le (by simp)).contDiffOn) ℭ α hC
    (fun i z => by simpa only [neg_div] using ((hBg i).2 z z.property).1)
    (fun i z => ((hBg i).2 z z.property).2.1)
    (fun i z => ((hBg i).2 z z.property).2.2)
    hDisp hGap hp G (fun i => (hG i).2.2.1) (fun i => (hG i).2.2.2) hWeak' j hj hjImm hjD

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedSmoothCorrection
