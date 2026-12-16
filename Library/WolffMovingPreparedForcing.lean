import WolffPreparedProfileData
import WolffPreparedPzeroForcing
import WolffRemappedFixedDomainAtlas
import WolffNestedInverseSheetLpRead
import WolffDevelopingSubdomainGraph
import WolffDevelopingSubdomainVolume

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M ι P : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [Fintype ι]

/-- Construct the forcing graph over the smaller solving region of the
moving sheets, using the same prepared profiles on every chart. -/
theorem exists_movingPreparedForcing {p : ℝ} (hp : 1 < p)
    (κ : M → E) (hκ : Continuous κ) (a : M → P) (γ : M → ℝ)
    (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (J₀ : E → E)
    (hJ₀ : ContDiff ℝ ∞ J₀)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (K L U : ι → Set E) (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hU : ∀ i, IsOpen (U i)) (hUL : ∀ i, U i ⊆ L i) (hLT : ∀ i, L i ⊆ (e i).target)
    (Q : ∀ i, PreparedProfileData hp (e i) (L i) a γ J₀ b θ V 4)
    (μ₀ : Measure M) [IsFiniteMeasure μ₀]
    (μ : ℝ → Measure M) [∀ h, IsFiniteMeasure (μ h)]
    (Φ : ℝ → M → E) (hΦ : ∀ h, Measurable (Φ h))
    (g : ℝ → ι → OpenPartialHomeomorph M E) (F : ℝ → ι → E ≃ₜ E)
    (D : Opens M) (hD : Nonempty D) (Ω : ι → Opens E)
    (hCover : (D : Set M) = ⋃ i, (e i).symm '' (Ω i : Set E))
    (hΩ : ∀ h i, F h i '' (Ω i : Set E) ⊆ (g h i).target)
    (hInverse : ∀ h i, ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hg : ∀ h i, EqOn (g h i) (Φ h) (g h i).source)
    (hArea : ∀ h i,
      Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
        (μ h).restrict (g h i).source)
    {ε A₀ B₀ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA₀ : 1 ≤ A₀)
    (hVol : ∀ h ∈ Ioc (0 : ℝ) ε, μ h ≤ ENNReal.ofReal B₀ • μ₀)
    (hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      (F h i : E → E) = euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      ContDiffOn ℝ 3 ((F h i).symm : E → E) (F h i '' (Ω i : Set E)) ∧
      MapsTo (F h i).symm (F h i '' (Ω i : Set E)) (K i) ∧
      ∀ x ∈ F h i '' (Ω i : Set E), ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A₀) :
    ∃ (Ω' : ℝ → ι → Opens E) (J : ∀ h i, Lp ℝ 2 ((μ h).restrict D) →L[ℝ] ChartValue (Ω' h i)),
      (∀ h i, (Ω' h i : Set E) = F h i '' (Ω i : Set E)) ∧
      (∀ h i u, ‖J h i u‖ ≤ ‖u‖) ∧
      (∀ h i u, (J h i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω' h i)]
        (u : M → ℝ) ∘ (g h i).symm) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) η,
        ∃ err : ChartSobolevGraph (Ω' h) 2 (J h),
          (∀ i, let β := ((F h i).symm : E → E)
            let P₀ (x : E) := parametricAdaptedJacobian hp (Q i).B (Q i).Θ (h,β x,β x 1/h)
            (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω' h i)]
              wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J₀ ((Q i).W.curry h) (Q i).Γ β P₀) ∧
          normalizedSurfaceGraphNorm h err ≤ C*h^4 := by
  classical
  choose Ω' A hΩeq hTarget hA using fun h => exists_remapped_fixedDomainAtlas
    (μ h) (Φ h) (hΦ h) e (g h) (F h) (hInverse h) (hg h) (hArea h) D hD Ω (hΩ h) hCover
  have hPhysical (h : ℝ) (i : ι) : (g h i).symm '' (Ω' h i : Set E) ⊆ D := by
    rw [hΩeq h i,hInverse h i,image_image]
    rintro _ ⟨q,hq,rfl⟩
    have hqD : (e i).symm q ∈ (D : Set M) :=
      hCover.symm ▸ mem_iUnion_of_mem i (mem_image_of_mem _ hq)
    simpa only [Function.comp_apply,(F h i).symm_apply_apply] using hqD
  have hJ (h : ℝ) (i : ι) := exists_nestedInverseSheet_chartReadL_of_window (μ h) (g h i)
    (hArea h i) (Ω := Ω' h i) le_rfl (hTarget h i) (hPhysical h i)
  choose J J' hNorm hNorm' hRead hRead' hSame using hJ
  let ν (h : ℝ) := developingSubdomainMeasure (μ h) D
  let (h : ℝ) : IsFiniteMeasure (ν h) := isFiniteMeasure_developingSubdomainMeasure (μ h) D
  let R (h : ℝ) := developingSubdomainChartRead (μ h) D (J h)
  have hR (h : ℝ) (v : Lp ℝ 2 (ν h)) (i : ι) :
      (R h i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω' h i)] (v : D → ℝ) ∘ (A h).read i := by
    apply developingSubdomainChartRead_ae (μ h) D (A h) (J h)
    intro w j
    refine (hRead h j w).trans ?_
    filter_upwards [ae_restrict_mem (Ω' h j).isOpen.measurableSet] with q hq
    exact congrArg (w : M → ℝ) ((congrFun (hInverse h j) q).trans (hA h j q hq).symm)
  obtain ⟨B,_,hMass⟩ := exists_uniform_developingSubdomainVolume μ₀ μ
    (Ioc (0 : ℝ) ε) B₀ hVol
  have hβ' (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) :
      ContDiffOn ℝ 3 ((F h i).symm : E → E) (Ω' h i) ∧
      MapsTo (F h i).symm (Ω' h i) (K i) ∧
      ∀ x ∈ Ω' h i, ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A₀ := by
    have hEq : (Ω' h i : Set E) = (F h i) '' (Ω i : Set E) := hΩeq h i
    obtain ⟨hs,hm,hb⟩ := hβ h hh i
    refine ⟨hEq.symm ▸ hs,hEq.symm ▸ hm,fun x hx => hb x ?_⟩
    rw [← hEq]
    exact hx
  have hRes := exists_prepared_pzero_forcingOnAtlas hp κ hκ a γ b θ V J₀ hJ₀ e he
    (fun i => (Q i).B) (fun i => (Q i).Θ) (fun i => (Q i).Γ) (fun i => (Q i).W)
    (fun i => (Q i).smooth_B) (fun i => (Q i).smooth_Θ) (fun i => (Q i).smooth_W)
    (fun i => (Q i).periodic) (fun i => (Q i).smooth_Γ) (fun i => (Q i).positive_Γ)
    (fun i => (Q i).smooth_log) U K hU hK hKU (fun i => (hUL i).trans (hLT i))
    (fun i z hz => (Q i).slow_germs z (hUL i hz))
    (fun i z hz => (Q i).profile_germ z (hUL i hz))
    (fun i q hq => (Q i).weight_germ q (hUL i hq))
    (fun i q hq => (Q i).residual q (hUL i hq))
    (Subtype.val : D → M) ν Ω' A R hR F hε hε₁ hA₀ (fun h hh => hMass h hh D)
    hF hβ' (fun h _ i x hx => hA h i x hx)
  obtain ⟨η,hη,hηε,C,hC,hErr⟩ := hRes
  refine ⟨Ω',J,hΩeq,hNorm,hRead,η,hη,hηε,C,hC,fun h hh => ?_⟩
  obtain ⟨err,hErrRead,hErrNorm⟩ := hErr h hh
  let I := developingSubdomainGraphEquiv (μ h) D 2 (J h)
  let err₀ := I.symm err
  refine ⟨err₀,fun i => hErrRead i,?_⟩
  have hN := developingSubdomainGraphEquiv_normalizedNorm (μ h) D h (J h) err₀
  change normalizedSurfaceGraphNorm h (I (I.symm err)) = normalizedSurfaceGraphNorm h err₀ at hN
  rw [I.apply_symm_apply] at hN
  exact hN ▸ hErrNorm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_movingPreparedForcing
