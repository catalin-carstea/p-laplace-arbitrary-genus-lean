import WeightedSecondConductivity
import WeightedSecondRho

/-!
# The weighted bound for the second solution (Lemma 9 via Lemma 7)

In Lemma 9 (`inverse-uniqueness.tex`, transfer of a holomorphic trace) one needs, for the
solution `v₂` on surface 2 with the trace of the CGO solution `v₁` of surface 1,
`sup_M e^{-εth} s₂ |dv₂|_{g₂} ≤ C₀ t` for large `t`, `ε = ±1`. This file assembles it from
Lemma 7 (`weighted_gradient_bound_core`) and named inputs.

Fixed data (independent of `h`, `τ = εt` and of the solution):
* a finite holomorphic chart family `F` covering the compact `X ⊇ M`, with the right inverse `R` of
  `∂̄` (Lemma 3);
* the metric weight `G = |dz|_g⁻²` (`WeightLaw`, continuous and positive on the core slices, `C¹`
  on the interior slices);
* the readings `m i = log |dz|_g`, `C²` near the core slices of `M`;
* `ChartSubharmonicFamily F M` (step (i)): finitely many functions `g l` holomorphic near `M`
  whose differentials have no common zero on `M`; `ρ = ∑ |g l|²`;
* a bound `c` for `|∂̄A| ≤ c |A|` (`c = sup |s_z| / s`, see `conductivity_field_bound`).

Per solution (`RealComponentData`, step (ii)): the chart readings `a = A` (`(1,0)`-form) and
`d = ∂̄A` (`(1,1)`-form) of the field `A = s ∂u` of a real component `u`, regular on the slices
of `X`, with `|d| ≤ c |a|`, and `Φ = |a| e^{m - τ h}` in the charts.

Results:
* `exists_weighted_bound_real` : `∃ E`, for all `τ`, harmonic `h` and real data,
  `sup_M Φ ≤ E sup_{∂M} Φ`.
* `exists_weighted_bound_complex` : the same with `2 E` for `Φ ≤ Φ₁ + Φ₂`, `Φ_k ≤ Φ`.
* `second_solution_lemma7` : the hypothesis `hL7` of `weighted_strip_bound_of_lemma7`.
* `second_solution_weighted_bound` : `SecondSolutionWeightedBound` from
  `SecondBoundaryBound` (step (iii), the boundary estimate).
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}

/-- A bound over all core slices of a compact set, for finitely many charts. -/
theorem exists_bound_coreSlices [Fintype ι] [T2Space Y] {E : Type*} [NormedAddCommGroup E]
    {F : HolChartFamily Y ι} {X : Set Y} (hX : IsCompact X) {f : ι → ℂ → E}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ F.coreSlice X i, ‖f i z‖ ≤ C := by
  have hb : ∀ i, ∃ C, ∀ z ∈ F.coreSlice X i, ‖f i z‖ ≤ C := fun i =>
    (F.isCompact_coreSlice hX i).exists_bound_of_continuousOn (hf i)
  choose C hC using hb
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i z hz => ?_⟩
  have h1 : |C i| ≤ ∑ j, |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact (hC i z hz).trans ((le_abs_self _).trans h1)

theorem coreOpenSlice_interior_subset_interiorSlice {F : HolChartFamily Y ι} {M X : Set Y}
    (hMX : M ⊆ X) (i : ι) : F.coreOpenSlice (interior M) i ⊆ F.interiorSlice X i :=
  fun _ hz => ⟨hz.2.1, interior_mono hMX hz.2.2⟩

theorem coreOpenSlice_interior_subset_coreSlice {F : HolChartFamily Y ι} {M : Set Y} (i : ι) :
    F.coreOpenSlice (interior M) i ⊆ F.coreSlice M i :=
  coreOpenSlice_subset_coreSlice interior_subset i

/-- **Step (i), the strictly subharmonic `ρ`**: finitely many functions `g l` on `Y`, continuous
on `M`, holomorphic in every chart on open sets `O i` containing the core slices of `M`, whose
chart derivatives have no common zero on the core slices of `M`. (From Lemma 4,
`exists_holomorphic_jets`, and compactness.) -/
def ChartSubharmonicFamily (F : HolChartFamily Y ι) (M : Set Y) : Prop :=
  ∃ (n : ℕ) (g : Fin n → Y → ℂ) (O : ι → Set ℂ), (∀ i, IsOpen (O i)) ∧
    (∀ i, F.coreSlice M i ⊆ O i) ∧ (∀ l, ContinuousOn (g l) M) ∧
    (∀ l i, DifferentiableOn ℂ (fun z => g l ((F.chart i).symm z)) (O i)) ∧
    ∀ i, ∀ z ∈ F.coreSlice M i, ∃ l, deriv (fun z => g l ((F.chart i).symm z)) z ≠ 0

/-- **Step (ii), one real component.** Chart readings `a` (of `A = s ∂u`, a `(1,0)`-form) and
`d` (of `∂̄A`, a `(1,1)`-form) for a real solution `u`: continuous on the core slices of `X`, `C¹`
on its interior slices, `|d| ≤ c |a|` on the core slices, `∂̄a = d` over `interior M`; `Φ ≥ 0` is
continuous on `M` and reads `|a| e^{m - τ h}` in the charts over `interior M`. -/
def RealComponentData (F : HolChartFamily Y ι) (X M : Set Y) (m h : ι → ℂ → ℝ) (τ c : ℝ)
    (Φ : Y → ℝ) : Prop :=
  ∃ a d : ι → ℂ → ℂ, d ∈ F.formSpace 1 1 ∧ a ∈ F.formSpace 1 0 ∧
    (∀ i, ContinuousOn (d i) (F.coreSlice X i)) ∧ (∀ i, ContinuousOn (a i) (F.coreSlice X i)) ∧
    (∀ i, ContDiffOn ℝ 1 (d i) (F.interiorSlice X i)) ∧
    (∀ i, ContDiffOn ℝ 1 (a i) (F.interiorSlice X i)) ∧
    (∀ i, ∀ z ∈ F.coreSlice X i, ‖d i z‖ ≤ c * ‖a i z‖) ∧
    (∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i, dzbar (a i) z = d i z) ∧
    ContinuousOn Φ M ∧ (∀ p, 0 ≤ Φ p) ∧
    ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i,
      Φ ((F.chart i).symm z) = ‖a i z‖ * Real.exp (m i z - τ * h i z)

/-- The harmonic reading `h` over the cores of `interior M`. -/
def HarmonicReading (F : HolChartFamily Y ι) (M : Set Y) (h : ι → ℂ → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ 2 (h i) (F.coreOpenSlice (interior M) i)) ∧
    ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i, Δ (h i) z = 0

/-- **The bound `|∂̄A| ≤ c |A|` for the field of a real solution** (`σ = s²`): if `‖s_z‖ ≤ c s`,
`s > 0`, and `u` is a real `C²` solution of `s Δu + 2 ∇s · ∇u = 0` at `z`, then
`‖∂̄(s u_z)‖ ≤ c ‖s u_z‖` at `z`. -/
theorem conductivity_field_bound {s u : ℂ → ℝ} {z : ℂ} {c : ℝ}
    (hs : DifferentiableAt ℝ s z) (hs0 : 0 < s z)
    (hsc : ‖dz (fun w => (s w : ℂ)) z‖ ≤ c * s z)
    (hu : ContDiffAt ℝ 2 (fun w => (u w : ℂ)) z)
    (hdiv : (s z : ℂ) * Δ (fun w => (u w : ℂ)) z +
      2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ (fun w => (u w : ℂ)) z 1 +
        (fderiv ℝ s z I : ℂ) * fderiv ℝ (fun w => (u w : ℂ)) z I) = 0) :
    ‖dzbar (fun w => (s w : ℂ) * dz (fun w => (u w : ℂ)) w) z‖ ≤
      c * ‖(s z : ℂ) * dz (fun w => (u w : ℂ)) z‖ := by
  refine (norm_dzbar_sqConductivityField_real_le hs hs0 hu hdiv).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rwa [div_le_iff₀ hs0]

namespace ParametrixData

namespace FiniteRankCorrection

variable [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {F : HolChartFamily Y ι} {X : Set Y}
  {D : F.ParametrixData X}

/-- **Lemma 7 for the real components, with a uniform constant.** For the fixed data, there is
`E > 0` such that for every `τ`, every harmonic reading `h` and every real component
(`RealComponentData`), `Φ ≤ E S` on `M` whenever `Φ ≤ S` on the frontier of `M`. -/
theorem exists_weighted_bound_real (R : D.FiniteRankCorrection) (hX : IsCompact X) (hF : F.covers X)
    {M : Set Y} (hM : IsCompact M) (hMne : M.Nonempty) (hfr : (frontier M).Nonempty)
    (hMX : M ⊆ X)
    {G : ι → ℂ → ℝ} (hGlaw : WeightLaw F G) (hGc : ∀ i, ContinuousOn (G i) (F.coreSlice X i))
    (hGs : ∀ i, ContDiffOn ℝ 1 (G i) (F.interiorSlice X i))
    (hG0 : ∀ i, ∀ z ∈ F.coreSlice X i, 0 < G i z)
    (hG0' : ∀ i, ∀ z ∈ F.interiorSlice X i, 0 < G i z)
    {m : ι → ℂ → ℝ} {Om : ι → Set ℂ} (hOm : ∀ i, IsOpen (Om i))
    (hMOm : ∀ i, F.coreSlice M i ⊆ Om i) (hm : ∀ i, ContDiffOn ℝ 2 (m i) (Om i))
    (hρ : ChartSubharmonicFamily F M) {c : ℝ} (hc : 0 ≤ c) :
    ∃ E : ℝ, 0 < E ∧ ∀ (τ : ℝ) (h : ι → ℂ → ℝ) (Φ : Y → ℝ), HarmonicReading F M h →
      RealComponentData F X M m h τ c Φ →
      ∀ S, (∀ q ∈ frontier M, Φ q ≤ S) → ∀ p ∈ M, Φ p ≤ E * S := by
  have hKM : ∀ i, IsCompact (F.coreSlice M i) := fun i => F.isCompact_coreSlice hM i
  -- the constant `K`
  obtain ⟨K, hK⟩ := exists_laplacian_lower_bound hKM hOm hMOm hm
  -- the function `ρ` and the constant `δ`
  obtain ⟨n, g, O, hO, hMO, hgc, hgd, hgnz⟩ := hρ
  obtain ⟨hρ2, δ, hδ0, hδ⟩ := exists_strictSubharmonic_lower_bound (f := fun l i z =>
    g l ((F.chart i).symm z)) hKM hO hMO hgd hgnz
  set ρ : Y → ℝ := fun p => ∑ l, ‖g l p‖ ^ 2 with hρdef
  have hρc : ContinuousOn ρ M := continuousOn_finsetSum _ fun l _ => (hgc l).norm.pow 2
  obtain ⟨P, hP⟩ := hM.exists_bound_of_continuousOn hρc
  have hρ0 : ∀ p ∈ M, 0 ≤ ρ p := fun p _ => Finset.sum_nonneg fun l _ => by positivity
  have hρP : ∀ p ∈ M, ρ p ≤ P := fun p hp => (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (hP p hp))
  set L : ℝ := (|K| + 1) / δ
  have hL0 : 0 ≤ L := by positivity
  have hL : K < L * δ := by
    rw [div_mul_cancel₀ _ hδ0.ne']; linarith [le_abs_self K]
  -- the metric weight bound
  obtain ⟨Gmax, -, hGmax⟩ := exists_bound_coreSlices hX hGc
  have hGmax' : ∀ i, ∀ z ∈ F.coreSlice X i, G i z ≤ Gmax := fun i z hz =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hGmax i z hz))
  refine ⟨Real.exp (2 * (‖R.Sop hX‖ * c) + L * P), Real.exp_pos _, ?_⟩
  intro τ h Φ ⟨hh, hΔh⟩ hdata S hS
  obtain ⟨a, d, hd, ha, hdc, hac, hds, has, hda, hdza, hΦc, hΦ0, hΦA⟩ := hdata
  obtain ⟨hαm, hαc, hαs, hαb, hη, hαA⟩ :=
    regularizedAlpha_inputs hd ha hGlaw hdc hac hGc hds has hGs hG0 hG0' hGmax' hc hda
  obtain ⟨CA, -, hCA⟩ := exists_bound_coreSlices hX hac
  have hsub := coreOpenSlice_interior_subset_interiorSlice (F := F) hMX
  have hsubC : ∀ i, F.coreOpenSlice (interior M) i ⊆ F.coreSlice X i := fun i =>
    coreOpenSlice_subset_coreSlice (interior_subset.trans hMX) i
  have hsubM := coreOpenSlice_interior_subset_coreSlice (F := F) (M := M)
  refine R.weighted_gradient_bound_core hX hF hM hMne hfr hMX hαm hαc hαs hc hαb
    (A := a) (fun i => (has i).mono (hsub i)) (CA := CA) (fun i z hz => hCA i z (hsubC i hz))
    hη (fun n i z hz => ?_) hΦc hΦ0 hρc hρ0 hρP (m := m) (h := h)
    (ρ' := fun i z => ∑ l, ‖g l ((F.chart i).symm z)‖ ^ 2) (K := K) (δ := δ) (L := L)
    (fun i => (hm i).mono ((hsubM i).trans (hMOm i))) hh
    (fun i => (hρ2 i).mono ((hsubM i).trans (hMO i))) hΔh
    (fun i z hz => hK i z (hsubM i hz)) (fun i z hz => hδ i z (hsubM i hz)) hL0 hL hΦA
    (fun i z hz => rfl) hS
  rw [hdza i z hz]
  exact hαA n i z (hsubC i hz)

/-- **Lemma 7 for complex solutions, with a uniform constant.** If `Φ ≤ Φ₁ + Φ₂` and
`Φ₁, Φ₂ ≤ Φ` with real-component data for `Φ₁` and `Φ₂` (the real and imaginary parts), then
`Φ ≤ 2 E S` on `M` whenever `Φ ≤ S` on the frontier. -/
theorem exists_weighted_bound_complex (R : D.FiniteRankCorrection) (hX : IsCompact X) (hF : F.covers X)
    {M : Set Y} (hM : IsCompact M) (hMne : M.Nonempty) (hfr : (frontier M).Nonempty)
    (hMX : M ⊆ X)
    {G : ι → ℂ → ℝ} (hGlaw : WeightLaw F G) (hGc : ∀ i, ContinuousOn (G i) (F.coreSlice X i))
    (hGs : ∀ i, ContDiffOn ℝ 1 (G i) (F.interiorSlice X i))
    (hG0 : ∀ i, ∀ z ∈ F.coreSlice X i, 0 < G i z)
    (hG0' : ∀ i, ∀ z ∈ F.interiorSlice X i, 0 < G i z)
    {m : ι → ℂ → ℝ} {Om : ι → Set ℂ} (hOm : ∀ i, IsOpen (Om i))
    (hMOm : ∀ i, F.coreSlice M i ⊆ Om i) (hm : ∀ i, ContDiffOn ℝ 2 (m i) (Om i))
    (hρ : ChartSubharmonicFamily F M) {c : ℝ} (hc : 0 ≤ c) :
    ∃ E : ℝ, 0 < E ∧ ∀ (τ : ℝ) (h : ι → ℂ → ℝ) (Φ Φ₁ Φ₂ : Y → ℝ), HarmonicReading F M h →
      RealComponentData F X M m h τ c Φ₁ → RealComponentData F X M m h τ c Φ₂ →
      (∀ p, Φ p ≤ Φ₁ p + Φ₂ p) → (∀ p, Φ₁ p ≤ Φ p) → (∀ p, Φ₂ p ≤ Φ p) →
      ∀ S, (∀ q ∈ frontier M, Φ q ≤ S) → ∀ p ∈ M, Φ p ≤ E * S := by
  obtain ⟨E, hE, hbound⟩ := R.exists_weighted_bound_real hX hF hM hMne hfr hMX hGlaw hGc hGs
    hG0 hG0' hOm hMOm hm hρ hc
  refine ⟨2 * E, by positivity, fun τ h Φ Φ₁ Φ₂ hh h₁ h₂ hsum hle₁ hle₂ S hS => ?_⟩
  exact weighted_gradient_bound_complex (fun S hS => hbound τ h Φ₁ hh h₁ S hS)
    (fun S hS => hbound τ h Φ₂ hh h₂ S hS) hsum hle₁ hle₂ hS

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

/-- **Step (iii), the boundary estimate** (from the measured identity, equal currents and the CGO
asymptotics): `e^{-εth} s₂ |dv₂| ≤ Cbd t` on `∂M` for large `t`, `ε = ±1`. -/
def SecondBoundaryBound {Y : Type*} [TopologicalSpace Y] (M : Set Y) (Φ : ℝ → ℝ → Y → ℝ) :
    Prop :=
  ∃ Cbd : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ q ∈ frontier M, Φ ε t q ≤ Cbd * t

/-- **The weighted bound for the second solution**: `e^{-εth} s₂ |dv₂| ≤ C₀ t` on `M` for large
`t`, `ε = ±1`. -/
def SecondSolutionWeightedBound {Y : Type*} (M : Set Y) (Φ : ℝ → ℝ → Y → ℝ) : Prop :=
  ∃ C₀ : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ M, Φ ε t p ≤ C₀ * t

namespace HolChartFamily

namespace ParametrixData

namespace FiniteRankCorrection

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {F : HolChartFamily Y ι} {X : Set Y}
  {D : F.ParametrixData X}

/-- **The hypothesis `hL7` of `weighted_strip_bound_of_lemma7`** for the second solutions:
if for all `ε, t` the function `Φ ε t` (`e^{-εth} s₂ |dv₂|_{g₂}`) is dominated by the sum of its
real and imaginary components `Φ₁ ε t`, `Φ₂ ε t` (each dominated by `Φ ε t`), with
`RealComponentData` for `τ = εt`, then there is `E` with: `Φ ε t ≤ S` on `∂M` implies
`Φ ε t ≤ E S` on `M`. -/
theorem second_solution_lemma7 (R : D.FiniteRankCorrection) (hX : IsCompact X) (hF : F.covers X)
    {M : Set Y} (hM : IsCompact M) (hMne : M.Nonempty) (hfr : (frontier M).Nonempty)
    (hMX : M ⊆ X)
    {G : ι → ℂ → ℝ} (hGlaw : WeightLaw F G) (hGc : ∀ i, ContinuousOn (G i) (F.coreSlice X i))
    (hGs : ∀ i, ContDiffOn ℝ 1 (G i) (F.interiorSlice X i))
    (hG0 : ∀ i, ∀ z ∈ F.coreSlice X i, 0 < G i z)
    (hG0' : ∀ i, ∀ z ∈ F.interiorSlice X i, 0 < G i z)
    {m : ι → ℂ → ℝ} {Om : ι → Set ℂ} (hOm : ∀ i, IsOpen (Om i))
    (hMOm : ∀ i, F.coreSlice M i ⊆ Om i) (hm : ∀ i, ContDiffOn ℝ 2 (m i) (Om i))
    (hρ : ChartSubharmonicFamily F M) {c : ℝ} (hc : 0 ≤ c)
    {h : ι → ℂ → ℝ} (hh : HarmonicReading F M h) {Φ Φ₁ Φ₂ : ℝ → ℝ → Y → ℝ}
    (h₁ : ∀ ε t, RealComponentData F X M m h (ε * t) c (Φ₁ ε t))
    (h₂ : ∀ ε t, RealComponentData F X M m h (ε * t) c (Φ₂ ε t))
    (hsum : ∀ ε t p, Φ ε t p ≤ Φ₁ ε t p + Φ₂ ε t p) (hle₁ : ∀ ε t p, Φ₁ ε t p ≤ Φ ε t p)
    (hle₂ : ∀ ε t p, Φ₂ ε t p ≤ Φ ε t p) :
    ∃ E : ℝ, 0 < E ∧
      ∀ ε t S, (∀ q ∈ frontier M, Φ ε t q ≤ S) → ∀ p ∈ M, Φ ε t p ≤ E * S := by
  obtain ⟨E, hE, hb⟩ := R.exists_weighted_bound_complex hX hF hM hMne hfr hMX hGlaw hGc hGs
    hG0 hG0' hOm hMOm hm hρ hc
  exact ⟨E, hE, fun ε t S hS => hb (ε * t) h (Φ ε t) (Φ₁ ε t) (Φ₂ ε t) hh (h₁ ε t) (h₂ ε t)
    (hsum ε t) (hle₁ ε t) (hle₂ ε t) S hS⟩

/-- **The weighted bound for the second solution (Lemma 9 via Lemma 7).** With the fixed data,
real-component data for `τ = εt` eventually in `t` (`ε = ±1`) and the boundary estimate
`SecondBoundaryBound`, `SecondSolutionWeightedBound` holds: `Φ ε t ≤ C₀ t` on `M`. -/
theorem second_solution_weighted_bound (R : D.FiniteRankCorrection) (hX : IsCompact X) (hF : F.covers X)
    {M : Set Y} (hM : IsCompact M) (hMne : M.Nonempty) (hfr : (frontier M).Nonempty)
    (hMX : M ⊆ X)
    {G : ι → ℂ → ℝ} (hGlaw : WeightLaw F G) (hGc : ∀ i, ContinuousOn (G i) (F.coreSlice X i))
    (hGs : ∀ i, ContDiffOn ℝ 1 (G i) (F.interiorSlice X i))
    (hG0 : ∀ i, ∀ z ∈ F.coreSlice X i, 0 < G i z)
    (hG0' : ∀ i, ∀ z ∈ F.interiorSlice X i, 0 < G i z)
    {m : ι → ℂ → ℝ} {Om : ι → Set ℂ} (hOm : ∀ i, IsOpen (Om i))
    (hMOm : ∀ i, F.coreSlice M i ⊆ Om i) (hm : ∀ i, ContDiffOn ℝ 2 (m i) (Om i))
    (hρ : ChartSubharmonicFamily F M) {c : ℝ} (hc : 0 ≤ c)
    {h : ι → ℂ → ℝ} (hh : HarmonicReading F M h) {Φ Φ₁ Φ₂ : ℝ → ℝ → Y → ℝ}
    (hdata : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop,
      RealComponentData F X M m h (ε * t) c (Φ₁ ε t) ∧
      RealComponentData F X M m h (ε * t) c (Φ₂ ε t) ∧
      (∀ p, Φ ε t p ≤ Φ₁ ε t p + Φ₂ ε t p) ∧ (∀ p, Φ₁ ε t p ≤ Φ ε t p) ∧
      (∀ p, Φ₂ ε t p ≤ Φ ε t p))
    (hbd : SecondBoundaryBound M Φ) :
    SecondSolutionWeightedBound M Φ := by
  obtain ⟨E, -, hb⟩ := R.exists_weighted_bound_complex hX hF hM hMne hfr hMX hGlaw hGc hGs
    hG0 hG0' hOm hMOm hm hρ hc
  obtain ⟨Cbd, hCbd⟩ := hbd
  refine ⟨E * Cbd, fun ε hε => ?_⟩
  filter_upwards [hdata ε hε, hCbd ε hε] with t ⟨h₁, h₂, hsum, hle₁, hle₂⟩ ht p hp
  have := hb (ε * t) h (Φ ε t) (Φ₁ ε t) (Φ₂ ε t) hh h₁ h₂ hsum hle₁ hle₂ (Cbd * t) ht p hp
  linarith

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_bound_coreSlices
#print axioms PLaplaceGenus.HolChartFamily.conductivity_field_bound
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_weighted_bound_real
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_weighted_bound_complex
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.second_solution_lemma7
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.second_solution_weighted_bound
