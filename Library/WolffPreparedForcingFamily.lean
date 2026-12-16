import WolffMovingPreparedForcing
import WolffActualReferenceMovingTransitions

noncomputable section

set_option maxHeartbeats 950000

open Function Filter MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M ι P : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [Fintype ι]

/-- The actual forcing graph on the smaller subdomain, with precisely
the windows used by the forcing extension and a common fourth-order bound. -/
theorem exists_preparedForcingGraphFamily
    {p : ℝ} (hp : 1 < p) (κ : M → E) (hκ : Continuous κ)
    (a : M → P) (γ : M → ℝ) (b θ : ℝ × P → ℝ)
    (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (J₀ : E → E) (hJ₀ : ContDiff ℝ ∞ J₀)
    {c : ι → RelativelyCompactSurfaceChart M} {e : ι → OpenPartialHomeomorph M E}
    (he : ∀ i, EqOn (e i) κ (e i).source)
    {D : Opens M} {G : Set M} (hD : Nonempty D)
    (R : ReferenceDevelopingWindows c e D G)
    (K : ι → Set E) (hK : ∀ i, K i ⊆ (e i).target)
    (hVK : ∀ i, (R.Vdev i : Set E) ⊆ K i)
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J₀ b θ V 4)
    (μ₀ : Measure M) [IsFiniteMeasure μ₀] (μ : ℝ → Measure M) [∀ h, IsFiniteMeasure (μ h)]
    (Φ : ℝ → M → E) (hΦ : ∀ h, Measurable (Φ h))
    (g : ℝ → ι → OpenPartialHomeomorph M E) (F : ℝ → ι → E ≃ₜ E)
    (hTarget : ∀ h i, F h i '' (R.Vdev i : Set E) ⊆ (g h i).target)
    (hInv : ∀ h i, ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hg : ∀ h i, EqOn (g h i) (Φ h) (g h i).source)
    (hArea : ∀ h i, Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
      (μ h).restrict (g h i).source)
    {ε A B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hVol : ∀ h ∈ Ioc (0 : ℝ) ε, μ h ≤ ENNReal.ofReal B • μ₀)
    (hF : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      (F h i : E → E) = euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h))
    (hInvSmooth : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hJet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i x, x ∈ F h i '' (R.Vdev i : Set E) →
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
      h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A) :
    let Ω (h : ℝ) (i : ι) := modulatedDevelopingWindow (F h i) (R.Ωdev i)
    ∃ J : ∀ h i, Lp ℝ 2 ((μ h).restrict D) →L[ℝ] ChartValue (Ω h i),
      (∀ h i f, (J h i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
        (f : M → ℝ) ∘ (g h i).symm) ∧
      ∃ η C : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) η,
        ∃ err : ChartSobolevGraph (Ω h) 2 (J h),
          (∀ i, let β := ((F h i).symm : E → E)
            let P₀ (x : E) := parametricAdaptedJacobian hp (Q i).B (Q i).Θ (h,β x,β x 1/h)
            (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
              wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J₀ ((Q i).W.curry h) (Q i).Γ β P₀) ∧
          normalizedSurfaceGraphNorm h err ≤ C*h^4 := by
  intro Ω
  have hCore (i : ι) : (R.Ωdev i : Set E) ⊆ R.L₀ i := (R.developing_buffers i).2.2.1
  have hWide (i : ι) : R.L₀ i ⊆ R.Vdev i := (R.developing_buffers i).2.2.2.1
  have hβ (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) :
      ContDiffOn ℝ 3 ((F h i).symm : E → E) (F h i '' (R.Ωdev i : Set E)) ∧
      MapsTo (F h i).symm (F h i '' (R.Ωdev i : Set E)) (R.L₀ i) ∧
      ∀ x ∈ F h i '' (R.Ωdev i : Set E), ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A := by
    refine ⟨((hInvSmooth h hh i).of_le (by simp)).contDiffOn,?_,?_⟩
    · rintro _ ⟨q,hq,rfl⟩
      rw [(F h i).symm_apply_apply]
      exact hCore i hq
    · exact fun x hx => hJet h hh i x (image_mono ((hCore i).trans (hWide i)) hx)
  obtain ⟨Ω',J,hΩ',_,hReads,η,hη,hηε,C,hC,hErr⟩ :=
    exists_movingPreparedForcing hp κ hκ a γ b θ V J₀ hJ₀ e he R.L₀ K (fun i => R.Vdev i)
      (fun i => (R.developing_buffers i).1) hWide (fun i => (R.Vdev i).isOpen) hVK hK Q μ₀ μ
      Φ hΦ g F D hD R.Ωdev R.cover
      (fun h i => (image_mono ((hCore i).trans (hWide i))).trans (hTarget h i))
      hInv hg hArea hε hε₁ hA hVol hF hβ
  have hEq : Ω' = Ω := funext fun h => funext fun i => Opens.ext (hΩ' h i)
  subst Ω'
  exact ⟨J,hReads,η,C,hη,hηε,hC,hErr⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedForcingGraphFamily
