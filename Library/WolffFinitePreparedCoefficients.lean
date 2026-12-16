import WolffPreparedChartEstimates
import WolffMovingProtectedWindows

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff BigOperators Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "Axis" => EuclideanSpace.single (𝕜 := ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [Fintype ι]

/-- A finite family of prepared sheets has a single annulus budget and
common principal and log-covector bounds over the whole moving cover. -/
theorem exists_finite_preparedChartCoefficientBounds
    {p : ℝ} {hp : 1 < p}
    {e : ι → OpenPartialHomeomorph M E} {K : ι → Set E} {a : M → P}
    {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N)
    (U : ι → Opens E) (hK : ∀ i, IsCompact (K i)) (hUK : ∀ i, (U i : Set E) ⊆ K i)
    (F : ℝ → ι → E ≃ₜ E) {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hSmooth : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hJet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ x ∈ F h i '' (U i : Set E),
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A) :
    let B (i : ι) (h : ℝ) := modulatedPrincipalCoefficient hp ((Q i).B.curry h)
      ((Q i).Θ.curry h) ((Q i).W.curry h) (fun i _ => chartAxis i) h (F h i).symm
    let ℓ (i : ι) (h : ℝ) (x : E) (j : Fin 2) :=
      fderiv ℝ ((Real.log ∘ (Q i).Γ) ∘ (F h i).symm) x (chartAxis j)
    ∃ η C D : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ C ∧ 0 ≤ D ∧
      (∀ h ∈ Ioc (0 : ℝ) η, ∀ i q, q ∈ K i →
        (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp ((Q i).B.curry h) ((Q i).Θ.curry h)
          ((Q i).W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖) ∧
      (∀ h ∈ Ioc (0 : ℝ) η, ∀ i j k x, x ∈ F h i '' (U i : Set E) → ∀ n ≤ 3,
        h^n * ‖iteratedFDeriv ℝ n (fun y => B i h y j k - (1 : Mat₂) j k) x‖ ≤ C*h) ∧
      (∀ h ∈ Ioc (0 : ℝ) η, ∀ i x, x ∈ F h i '' (U i : Set E) → ∀ j,
        |ℓ i h x j| ≤ D ∧ ∀ k : Fin 2, |h * fderiv ℝ (ℓ i h · j) x (Axis k 1)| ≤ D) := by
  classical
  intro B ℓ
  have hMaps (h : ℝ) (i : ι) : MapsTo (F h i).symm (F h i '' (U i : Set E)) (K i) := by
    rintro _ ⟨q,hq,rfl⟩
    rw [Homeomorph.symm_apply_apply]
    exact hUK i hq
  have hData (i : ι) := (Q i).exists_chart_coefficient_bounds (hK i)
    (fun h => (F h i).symm) (fun h => F h i '' (U i : Set E)) hε hε₁ hA
    (fun h _ => (F h i).isOpenMap _ (U i).isOpen)
    (fun h hh => ⟨((hSmooth h hh i).of_le (by simp)).contDiffOn,hMaps h i,hJet h hh i⟩)
  choose η C D hη _ hC hD hAnn hPrincipal hDrift using hData
  obtain ⟨r,hr,hSub⟩ := exists_pos_le_finite η hη
  let r₀ := min r ε
  let C₀ := ∑ i, C i
  let D₀ := ∑ i, D i
  have hDom {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) r₀) (i : ι) : h ∈ Ioc (0 : ℝ) (η i) :=
    ⟨hh.1,hh.2.trans ((min_le_left ..).trans (hSub i))⟩
  refine ⟨r₀,C₀,D₀,lt_min hr hε,min_le_right ..,Finset.sum_nonneg fun i _ => hC i,
    Finset.sum_nonneg fun i _ => hD i,?_,?_,?_⟩
  · exact fun h hh i q hq => hAnn i h (hDom hh i) q hq
  · intro h hh i j k x hx n hn
    have hCi : C i ≤ C₀ := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i)
    exact (hPrincipal i h (hDom hh i) j k x hx n hn).trans (mul_le_mul_of_nonneg_right hCi hh.1.le)
  · intro h hh i x hx j
    have hDi : D i ≤ D₀ := Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ i)
    obtain ⟨h₀,h₁⟩ := hDrift i h (hDom hh i) x hx j
    exact ⟨h₀.trans hDi,fun k => (h₁ k).trans hDi⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_finite_preparedChartCoefficientBounds
