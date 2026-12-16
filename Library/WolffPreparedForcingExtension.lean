import WolffPreparedForcingFamily
import WolffActualMovingForcingExtension

noncomputable section

set_option maxHeartbeats 2600000

open Function Filter MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] [ChartedSpace H M]
  [IsManifold HS ∞ M]

/-- The physical forcing and the H² extension are selected for the same moving
windows. The small wavelength bound and both norm constants are independent of
the later full-disc correction atlas. -/
theorem exists_preparedForcingExtension
    {p : ℝ} (hp : 1 < p) (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {D G : Opens M} (hD : Nonempty D) (hDG : closure (D : Set M) ⊆ G)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκI : ∀ x, Injective (mfderiv HS IE κ x))
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, EqOn (e i) κ (e i).source)
    (hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    (R : ReferenceDevelopingWindows c e D G)
    (a : M → P) (γ : M → ℝ) (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ)
    (J₀ : E → E) (hJ₀ : ContDiff ℝ ∞ J₀)
    (K : ι → Set E) (hK : ∀ i, K i ⊆ (e i).target) (hVK : ∀ i, (R.Vdev i : Set E) ⊆ K i)
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J₀ b θ V 4)
    (Φ : ℝ → M → E) (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    (hΦ : ∀ h, ContMDiff HS IE ∞ (Φ h))
    (hTarget : ∀ h i, F h i '' (R.Vdev i : Set E) ⊆ (g h i).target)
    (hRead : ∀ h i, ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hg : ∀ h i, EqOn (g h i) (Φ h) (g h i).source)
    (hArea : ∀ h i, Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
      (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source)
    {ε A B d L C₁ C₂ : ℝ} (hε : 0 < ε) (hOne : ε ≤ 1)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (hL : 0 < L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦI : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hVol : ∀ h ∈ Ioc (0 : ℝ) ε, surfaceDevelopingAreaMeasure c (Φ h) ρ ≤
      ENNReal.ofReal C₁ • surfaceDevelopingAreaMeasure c κ ρ)
    (hVol' : ∀ h ∈ Ioc (0 : ℝ) ε, surfaceDevelopingAreaMeasure c κ ρ ≤
      ENNReal.ofReal C₂ • surfaceDevelopingAreaMeasure c (Φ h) ρ)
    (hEq : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      (F h i : E → E) = euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ (F h i : E → E))
    (hInv : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hFjet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ q ∈ R.Vdev i,
      d ≤ (fderiv ℝ (F h i : E → E) q).det ∧
      ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ B ∧
      h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ B)
    (hIjet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ q ∈ modulatedDevelopingWindow (F h i) (R.Vdev i),
      L⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) q).det| ∧
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) q‖ ≤ A ∧
      h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) q‖ ≤ A) :
    let μ (h : ℝ) := surfaceDevelopingAreaMeasure c (Φ h) ρ
    let Ω (h : ℝ) i := modulatedDevelopingWindow (F h i) (R.Ωdev i)
    let W (h : ℝ) i := modulatedDevelopingWindow (F h i) (R.Vdev i)
    let hDg : D ≤ G := subset_closure.trans hDG
    ∃ J : ∀ h i, Lp ℝ 2 ((μ h).restrict D) →L[ℝ] ChartValue (Ω h i),
      (∀ h i f, (J h i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
        (f : M → ℝ) ∘ (g h i).symm) ∧
      ∃ η C_E Cext : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ C_E ∧ 0 ≤ Cext ∧
        ∀ h ∈ Ioc (0 : ℝ) η,
          (∃ err : ChartSobolevGraph (Ω h) 2 (J h),
            (∀ i, let β := ((F h i).symm : E → E)
              let P₀ (x : E) := parametricAdaptedJacobian hp (Q i).B (Q i).Θ (h,β x,β x 1/h)
              (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
                wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J₀ ((Q i).W.curry h) (Q i).Γ β P₀) ∧
            normalizedSurfaceGraphNorm h err ≤ C_E * h^4) ∧
          ∀ J' : ∀ i, Lp ℝ 2 ((μ h).restrict G) →L[ℝ] ChartValue (W h i),
            (∀ i f, (J' i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (W h i)]
              (f : M → ℝ) ∘ (g h i).symm) →
            ∃ Ext : ChartSobolevGraph (Ω h) 2 (J h) →L[ℝ] ChartSobolevGraph (W h) 2 J',
              ∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set (μ h) hDg) (Ext f).val.1 = f.val.1 ∧
                Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤
                  Cext * Real.sqrt (chartSobolevGraphNormSq h f) := by
  intro μ Ω W hDg
  let : IsFiniteMeasure (surfaceDevelopingAreaMeasure c κ ρ) :=
    isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
  let (h : ℝ) : IsFiniteMeasure (μ h) := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc (hΦ h) ρ
  have hForcing := exists_preparedForcingGraphFamily hp κ hκ.continuous a γ b θ V J₀ hJ₀ he hD
    R K hK hVK Q (surfaceDevelopingAreaMeasure c κ ρ) μ Φ (fun h => (hΦ h).continuous.measurable)
    g F hTarget hRead hg hArea hε hOne hA hVol hEq hInv (fun h hh i q hq => (hIjet h hh i q hq).2)
  have hExt := exists_actualMovingForcingExtension_of_reads c hc ho ρ hρ R
    D.isOpen G.isOpen isClosed_closure.isCompact hDG κ hκ hκI he hSrc Φ F g hOne
    (zero_le_one.trans hA) hB hd hL hC₁ hC₂ (fun h _ => hΦ h) hΦI hVol hVol' (fun h _ => hRead h)
    hF hInv hFjet hIjet
  obtain ⟨J,hJ,η,C_E,hη,hηε,hCE,hErr⟩ := hForcing
  obtain ⟨Cext,hCext,hExtension⟩ := hExt
  refine ⟨J,hJ,η,C_E,Cext,hη,hηε,hCE,hCext,?_⟩
  intro h hh
  refine ⟨hErr h hh,fun J' hJ' => ?_⟩
  exact hExtension h ⟨hh.1,hh.2.trans hηε⟩ (J h) J' (hJ h) hJ'

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedForcingExtension
