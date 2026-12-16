import WolffPreparedRemappedSheets
import WolffPreparedProfileData

noncomputable section

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Extend the wavelength-indexed atlas by its unmodulated chart family
outside the small-wavelength interval. The small-wavelength sheets and
their exact physical area agree with the original moving data. -/
theorem exists_totalMovingSheetFamily {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκImm : ∀ x, Injective (mfderiv HS IE κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    {K : ι → Set E} (hKT : ∀ i, K i ⊆ (e i).target)
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N)
    (U : ι → Opens E) (hUK : ∀ i, (U i : Set E) ⊆ K i)
    (F₀ : ℝ → ι → E ≃ₜ E) {ε : ℝ}
    (hF₀ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (F₀ h i : E → E) =
      euclideanModulatedAdaptation hp h ((Q i).B.curry h) ((Q i).Θ.curry h)) :
    let Φ₀ (h : ℝ) := globalModulatedDeveloping hp h κ (fun x => b (h,a x)) (fun x => θ (h,a x))
    (∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ₀ h)) →
    (∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ₀ h) x)) →
    ∃ (Φ : ℝ → M → E) (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E),
      (∀ h, ContMDiff HS IE ∞ (Φ h)) ∧
      (∀ h ∈ Ioc (0 : ℝ) ε, Φ h = Φ₀ h ∧ F h = F₀ h ∧
        ∀ i, (g h i).source = (e i).symm '' (U i : Set E) ∧
          (g h i).target = F h i '' (U i : Set E)) ∧
      (∀ h i, F h i '' (U i : Set E) ⊆ (g h i).target ∧
        ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm ∧
        EqOn (g h i) (Φ h) (g h i).source ∧
        Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
          (surfaceDevelopingAreaMeasure c (Φ h) ρ).restrict (g h i).source) := by
  classical
  intro Φ₀ hΦ₀ hImm
  let B (h : ℝ) (x : M) := b (h,a x)
  let Θ (h : ℝ) (x : M) := θ (h,a x)
  have hB (h : ℝ) (i : ι) : EqOn (B h ∘ (e i).symm) ((Q i).B.curry h) (U i) :=
    fun q hq => (((Q i).slow_germs (h,q) (hUK i hq)).1.self_of_nhds).symm
  have hΘ (h : ℝ) (i : ι) : EqOn (Θ h ∘ (e i).symm) ((Q i).Θ.curry h) (U i) :=
    fun q hq => (((Q i).slow_germs (h,q) (hUK i hq)).2.self_of_nhds).symm
  obtain ⟨g₀,hg₀⟩ := exists_preparedRemappedSheets hp c hc horient ρ hρ κ B Θ
    (fun i => (Q i).B) (fun i => (Q i).Θ) e he hSrc U (fun i => (hUK i).trans (hKT i))
    F₀ hF₀ (fun h _ i => hB h i) (fun h _ i => hΘ h i) hΦ₀ hImm
  let Φ (h : ℝ) := if h ∈ Ioc (0 : ℝ) ε then Φ₀ h else κ
  let F (h : ℝ) : ι → E ≃ₜ E := if h ∈ Ioc (0 : ℝ) ε then F₀ h else fun _ => Homeomorph.refl E
  let g (h : ℝ) := if h ∈ Ioc (0 : ℝ) ε then g₀ h else e
  refine ⟨Φ,F,g,?_,?_,?_⟩
  · intro h
    by_cases hh : h ∈ Ioc (0 : ℝ) ε
    · simpa only [Φ,ite_eq_left hh] using hΦ₀ h hh
    · simpa only [Φ,ite_eq_right hh] using hκ
  · intro h hh
    simp only [Φ,F,g,ite_eq_left hh]
    exact ⟨True.intro,True.intro,fun i => ⟨(hg₀ h hh i).1,(hg₀ h hh i).2.1⟩⟩
  · intro h i
    by_cases hh : h ∈ Ioc (0 : ℝ) ε
    · obtain ⟨_,hT,hInv,hEq,hArea⟩ := hg₀ h hh i
      simp only [Φ,F,g,ite_eq_left hh]
      exact ⟨hT.ge,hInv,hEq,hArea⟩
    · simp only [Φ,F,g,ite_eq_right hh]
      refine ⟨?_,rfl,he i,
        map_inverseSheet_eq_developingArea c hc horient κ hκ hκImm ρ hρ i (e i) (he i) (hSrc i)⟩
      rintro _ ⟨q,hq,rfl⟩
      exact hKT i (hUK i hq)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_totalMovingSheetFamily
