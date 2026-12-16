import WolffRescaledCoefficientPatch
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Gradient BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)

/-- The same rescaled coefficients use any larger bounds on their jets. -/
theorem LocalRescaledDriftBounds.mono_constants
    {R lo hi M Czero Cdrift M₀ M₁ N Dzero Ddrift N₀ N₁ : ℝ}
    {A : E → G →L[ℝ] E} {b : E → E} {c : E → ℝ}
    (H : LocalRescaledDriftBounds R lo hi M Czero Cdrift M₀ M₁ A b c)
    (hM : M ≤ N) (h₀ : Czero ≤ Dzero) (hD : Cdrift ≤ Ddrift)
    (hN₀ : M₀ ≤ N₀) (hN₁ : M₁ ≤ N₁) :
    LocalRescaledDriftBounds R lo hi N Dzero Ddrift N₀ N₁ A b c := by
  refine ⟨H.principal_smooth,H.drift_smooth,H.mass_smooth,H.elliptic,
    fun x hx => (H.principal_norm x hx).trans hN₀,
    fun x hx => (H.principal_derivative x hx).trans hN₁,
    fun x hx => (H.mixed_mass x hx).trans h₀,
    fun i x hx => (H.mixed_drift i x hx).trans hD,?_,?_,?_⟩
  · intro l i j
    dsimp only
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := H.principal_jets l i j x hx
    exact ⟨h₁.trans hM,h₂.trans hM,h₃.trans hM,h₄.trans hM⟩
  · intro j x hx
    obtain ⟨h₁,h₂,h₃⟩ := H.drift_jets j x hx
    exact ⟨h₁.trans hM,h₂.trans hM,fun i => (h₃ i).trans hM⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := H.mass_jets x hx
    exact ⟨h₁.trans hM,h₂.trans hM,fun i => (h₃ i).trans hM⟩

/-- One wavelength budget and one coefficient bound suffice for a
finite family of rescaled chart estimates. -/
theorem exists_uniform_finite_localRescaledDriftBounds
    {ι : Type*} [Fintype ι] {R lo hi ε : ℝ} (hε : 0 < ε)
    (K : ℝ → ι → Set E)
    (A : ℝ → ι → E → E → G →L[ℝ] E)
    (b : ℝ → ι → E → E → E) (c : ℝ → ι → E → E → ℝ)
    (H : ∀ i, ∃ η M D₀ D₁ M₀ M₁ : ℝ, 0 < η ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ q ∈ K h i,
        LocalRescaledDriftBounds R lo hi M D₀ D₁ M₀ M₁ (A h i q) (b h i q) (c h i q)) :
    ∃ η N : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ N ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ i q, q ∈ K h i →
        LocalRescaledDriftBounds R lo hi N N N N N (A h i q) (b h i q) (c h i q) := by
  classical
  choose η M D₀ D₁ M₀ M₁ hη hData using H
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h ∈ Ioc (0 : ℝ) (η i) :=
    Filter.eventually_all.mpr fun i =>
      mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨η i,hη i,Subset.rfl⟩
  obtain ⟨δ,hδ,hSub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hAll
  let C (i : ι) := max 0 (max (M i) (max (D₀ i) (max (D₁ i) (max (M₀ i) (M₁ i)))))
  have hC (i : ι) : 0 ≤ C i := le_max_left _ _
  let N := ∑ i, C i
  have hCN (i : ι) : C i ≤ N :=
    Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)
  refine ⟨min δ ε,N,lt_min hδ hε,min_le_right ..,Finset.sum_nonneg fun i _ => hC i,?_⟩
  intro h hh i q hq
  have hhi := hSub ⟨hh.1,hh.2.trans (min_le_left ..)⟩ i
  have hLoc := hData i h hhi q hq
  refine hLoc.mono_constants ?_ ?_ ?_ ?_ ?_ <;>
    apply le_trans _ (hCN i) <;> simp [C,le_max_iff]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.LocalRescaledDriftBounds.mono_constants

#print axioms PLaplaceGenus.Wolff.exists_uniform_finite_localRescaledDriftBounds
