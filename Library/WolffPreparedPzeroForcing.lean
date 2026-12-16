import WolffParametricPzeroForcingOnAtlas
import WolffAmbientPzeroCocycle
import WolffPreparedProfileResidualRegular

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι M P X : Type*} [Fintype ι] [TopologicalSpace M]
  [MeasurableSpace X]

/-- The same prepared ambient profile gives an actual fourth-order
small forcing on the moving atlas. The overlap premise follows from
the protected reads of the physical scalar and conductivity. -/
theorem exists_prepared_pzero_forcingOnAtlas
    {p : ℝ} (hp : 1 < p)
    (κ : M → E) (hκ : Continuous κ) (a : M → P) (γ : M → ℝ)
    (b₀ θ₀ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ)
    (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (b θ : ι → ℝ × E → ℝ) (Γ : ι → E → ℝ)
    (W : ι → ℝ × (ℝ × (E × ℝ)) → ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hPer : ∀ i t h q, Periodic (fun s => W i (t,h,q,s)) (period p))
    (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hΓpos : ∀ i q, 0 < Γ i q)
    (hΓlog : ∀ i, ContDiff ℝ ∞ (wolffDevelopedLogConductivity (Γ i)))
    (U K : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ U i) (hKT : ∀ i, U i ⊆ (e i).target)
    (hSlow : ∀ i (z : ℝ × E), z.2 ∈ U i →
      (b i =ᶠ[𝓝 z] fun w => b₀ (w.1,a ((e i).symm w.2))) ∧
      (θ i =ᶠ[𝓝 z] fun w => θ₀ (w.1,a ((e i).symm w.2))))
    (hProfile : ∀ i (z : ℝ × (ℝ × (E × ℝ))), z.2.2.1 ∈ U i →
      W i =ᶠ[𝓝 z] fun w => V (w.1,w.2.1,a ((e i).symm w.2.2.1),w.2.2.2))
    (hγ : ∀ i q, q ∈ U i → Γ i =ᶠ[𝓝 q] γ ∘ (e i).symm)
    (hZero : ∀ i q, q ∈ U i → ∀ s n, n ≤ 4 → iteratedDeriv n (fun h =>
      jointProfileResidual p J (wolffDevelopedLogConductivity (Γ i))
        wolffDevelopedProfileDirection ((W i).curry h) (h,q,s)) 0 = 0)
    (r : X → M)
    (μ : ℝ → Measure X) [∀ h, IsFiniteMeasure (μ h)]
    (Ω : ℝ → ι → Opens E) (A : ∀ h, DevelopingScalarAtlas (μ h) (Ω h))
    (L : ∀ h i, Lp ℝ 2 (μ h) →L[ℝ] ChartValue (Ω h i))
    (hL : ∀ h v i, (L h i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
      (v : X → ℝ) ∘ (A h).read i)
    (F : ℝ → ι → E ≃ₜ E) {ε C₀ B₀ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC₀ : 1 ≤ C₀)
    (hVol : ∀ h ∈ Ioc (0 : ℝ) ε, ((μ h) univ).toReal ^ (2⁻¹ : ℝ) ≤ B₀)
    (hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      (F h i : E → E) = euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      ContDiffOn ℝ 3 ((F h i).symm : E → E) (Ω h i) ∧
      MapsTo (F h i).symm (Ω h i) (K i) ∧ ∀ x ∈ Ω h i,
        ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ C₀ ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ C₀)
    (hRead : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      EqOn (r ∘ (A h).read i) ((e i).symm ∘ (F h i).symm) (Ω h i)) :
    let β (h : ℝ) (i : ι) := ((F h i).symm : E → E)
    let P₀ (h : ℝ) (i : ι) (x : E) := parametricAdaptedJacobian hp (b i) (θ i)
      (h,β h i x,β h i x 1/h)
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) η,
      ∃ err : ChartSobolevGraph (Ω h) 2 (L h),
        (∀ i, (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
          wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((W i).curry h) (Γ i) (β h i) (P₀ h i)) ∧
        normalizedSurfaceGraphNorm h err ≤ C * h^4 := by
  intro β P₀
  have hFinite (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) :
      IsFiniteMeasure ((volume : Measure E).restrict (Ω h i)) := by
    have hPart : (Ω h i : Set E) ⊆ F h i '' K i := by
      intro x hx
      exact ⟨β h i x,(hβ h hh i).2.1 hx,(F h i).apply_symm_apply x⟩
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hPart).trans_lt ((hK i).image (F h i).continuous).measure_lt_top
  have hInv (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) (x : E) (_ : x ∈ Ω h i) :
      wolffDevelopedAdaptedMap hp h ((b i).curry h) ((θ i).curry h) (β h i x) = x := by
    rw [wolffDevelopedAdaptedMap_eq_euclidean hp hh.1.ne',← hF h hh i]
    exact (F h i).apply_symm_apply x
  have hReg (i : ι) := preparedProfileResidual_regular J hJ (Γ i) (hΓlog i) (W i) (hW i) (hPer i)
  have hOverlap (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) :=
    wolffAdaptedPzeroRead_agrees_of_preparedProfileSheets_comp hp hh.1 (A h) r
      κ hκ a γ b₀ θ₀ V J hJ e he U hKT b θ hb hθ W hW Γ hΓ hΓpos (β h) (P₀ h)
      (fun i => ((hβ h hh i).2.1).mono_right (hKU i)) (hRead h hh)
      hSlow hProfile hγ (fun _ _ _ => rfl)
  exact exists_parametric_pzero_forcingOnAtlas hp b θ Γ hb hθ (fun _ => J) W U K hU hK hKU
    4 μ Ω A L hL β P₀ hε hε₁ hC₀ hVol hFinite
    (fun h _ i => (F h i).symm.continuous.measurable) hβ hInv
    (fun _ _ _ _ _ => rfl) (fun i => (hReg i).1) (fun i => (hReg i).2) hZero hOverlap

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_prepared_pzero_forcingOnAtlas
