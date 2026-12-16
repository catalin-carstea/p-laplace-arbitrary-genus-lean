import WolffPreparedHomeomorphs
import WolffTotalMovingSheetFamily

noncomputable section

open Function Filter Metric MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- One literal moving atlas serves both the forcing windows and the
whole inverse cover, with exact area and the same forward and inverse jets. -/
theorem exists_preparedWavelengthSheets {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκI : ∀ x, Injective (mfderiv HS IE κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    {D₁ D₂ G : Set M}
    (R₁ : ReferenceDevelopingWindows c e D₁ D₂)
    (R₂ : ReferenceDevelopingWindows c e D₂ G)
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (R₁.L₁ i ∪ R₂.L₁ i) a γ J b θ V N)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let K (i : ι) := R₁.L₁ i ∪ R₂.L₁ i
    let U (i : ι) := R₁.Vdev i ⊔ R₂.Vdev i
    let Φ₀ (h : ℝ) := globalModulatedDeveloping hp h κ (fun x => b (h,a x)) (fun x => θ (h,a x))
    (∀ h ∈ Ioc (0 : ℝ) ε₀, ContMDiff HS IE ∞ (Φ₀ h)) →
    (∀ h ∈ Ioc (0 : ℝ) ε₀, ∀ x, Injective (mfderiv HS IE (Φ₀ h) x)) →
    ∃ (ε δ A C d D : ℝ) (Φ : ℝ → M → E)
      (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E),
      0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 ∧ 0 < δ ∧ 1 ≤ A ∧ 0 ≤ C ∧ 0 < d ∧ 0 < D ∧
      (∀ h, ContMDiff HS IE ∞ (Φ h)) ∧
      (∀ h i,
        F h i '' (U i : Set E) ⊆ (g h i).target ∧
        ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm ∧
        EqOn (g h i) (Φ h) (g h i).source ∧
        Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
          (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source) ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, Φ h = Φ₀ h ∧ ∀ i,
        (g h i).source = (e i).symm '' (U i : Set E) ∧
        (g h i).target = F h i '' (U i : Set E) ∧
        (F h i : E → E) =
          euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h) ∧
        ContDiff ℝ ∞ (F h i : E → E) ∧ ContDiff ℝ ∞ ((F h i).symm : E → E) ∧
        (∀ q ∈ K i, d ≤ (fderiv ℝ (F h i : E → E) q).det ∧
          (fderiv ℝ (F h i : E → E) q).det ≤ D ∧
          ‖iteratedFDeriv ℝ 1 (F h i : E → E) q‖ ≤ C ∧
          h * ‖iteratedFDeriv ℝ 2 (F h i : E → E) q‖ ≤ C) ∧
        (∀ x ∈ F h i '' (U i : Set E),
          D⁻¹ ≤ |(fderiv ℝ ((F h i).symm : E → E) x).det| ∧
          ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
          h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A ∧
          h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A) ∧
        (∀ q ∈ R₁.L₀ i, closedBall (F h i q) δ ⊆ F h i '' (R₁.Vdev i : Set E)) ∧
        (∀ q ∈ R₂.L₀ i, closedBall (F h i q) δ ⊆ F h i '' (R₂.Vdev i : Set E)) := by
  intro K U Φ₀ hΦ₀ hΦI
  have hU (i : ι) : (U i : Set E) ⊆ K i :=
    union_subset_union (R₁.developing_buffers i).2.2.2.2.1 (R₂.developing_buffers i).2.2.2.2.1
  have hK (i : ι) : K i ⊆ (e i).target :=
    union_subset (R₁.developing_buffers i).2.2.2.2.2 (R₂.developing_buffers i).2.2.2.2.2
  obtain ⟨ε₁,δ,A,C,d,D,F₀,hε₁,hOne,hδ,hA,hC,hd,hD,hMaps⟩ :=
    exists_preparedHomeomorphs hp R₁ R₂ Q
  let ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  have hDom₀ {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) ε) : h ∈ Ioc (0 : ℝ) ε₀ :=
    ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have hDom₁ {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) ε) : h ∈ Ioc (0 : ℝ) ε₁ :=
    ⟨hh.1,hh.2.trans (min_le_right ..)⟩
  obtain ⟨Φ,F,g,hΦ,hTrue,hAll⟩ := exists_totalMovingSheetFamily hp c hc horient ρ hρ κ hκ hκI
    e he hSrc hK Q U hU F₀ (ε := ε) (fun h hh i => (hMaps h (hDom₁ hh) i).1)
    (fun h hh => hΦ₀ h (hDom₀ hh)) (fun h hh => hΦI h (hDom₀ hh))
  refine ⟨ε,δ,A,C,d,D,Φ,F,g,hε,min_le_left ..,(min_le_right ..).trans hOne,hδ,hA,hC,hd,hD,hΦ,hAll,?_⟩
  intro h hh
  obtain ⟨hEq,hF,hGood⟩ := hTrue h hh
  refine ⟨hEq,fun i => ⟨(hGood i).1,(hGood i).2,?_⟩⟩
  rw [hF]
  exact hMaps h (hDom₁ hh) i

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedWavelengthSheets
