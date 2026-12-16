import HolChartFormsPartition

/-!
# Pushing chart coefficients to global coefficient families

For a holomorphic chart family `F`, a function `g : ℂ → ℂ` in the coordinates of chart `i`
defines the coefficient family `F.push p q i g` of a `(p, q)`-form: in chart `j` its coefficient is
`g (τ z) * τ' z ^ p * conj (τ' z) ^ q` on `overlap j i` (`τ = transition j i`) and `0` elsewhere.

* `HolChartFamily.push_mem` : the transformation law holds for every `g` (`push ∈ formSpace p q`).
* `HolChartFamily.push_eventuallyEq_zero` : if `g` has compact support in the target of chart `i`,
  the pushed coefficient vanishes near every point of `target j \ overlap j i`.
* `HolChartFamily.contDiffOn_push`, `push_mem_smoothFormSpace` : smoothness.
* `HolChartFamily.dzbar_push`, `dz_push` : `∂̄` and `∂` commute with the pushforward.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### Overlap cocycle -/

theorem transition_mem_overlap {i j k : ι} {z : ℂ} (hjk : z ∈ F.overlap j k)
    (hji : z ∈ F.overlap j i) : F.transition j k z ∈ F.overlap k i := by
  refine ⟨F.transition_mem_target hjk, ?_⟩
  rw [Set.mem_preimage, F.symm_transition hjk]
  exact hji.2

theorem mem_overlap_of_transition_mem {i j k : ι} {z : ℂ} (hjk : z ∈ F.overlap j k)
    (h : F.transition j k z ∈ F.overlap k i) : z ∈ F.overlap j i := by
  refine ⟨hjk.1, ?_⟩
  have h2 := h.2
  rw [Set.mem_preimage, F.symm_transition hjk] at h2
  exact h2

theorem transition_transition {i j k : ι} {z : ℂ} (hjk : z ∈ F.overlap j k) :
    F.transition k i (F.transition j k z) = F.transition j i z := by
  show F.chart i ((F.chart k).symm (F.transition j k z)) = F.chart i ((F.chart j).symm z)
  rw [F.symm_transition hjk]

theorem self_mem_overlap {i : ι} {z : ℂ} (hz : z ∈ (F.chart i).target) : z ∈ F.overlap i i :=
  ⟨hz, (F.chart i).map_target hz⟩

/-- Outside `overlap j i`, transitions avoid a compact subset `T` of the target of chart `i`
near every point of the target of chart `j`. -/
theorem eventually_transition_notMem [T2Space Y] {i j : ι} {T : Set ℂ} (hT : IsCompact T)
    (hTi : T ⊆ (F.chart i).target) {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hzi : z ∉ F.overlap j i) :
    ∀ᶠ w in 𝓝 z, w ∈ F.overlap j i → F.transition j i w ∉ T := by
  set S : Set Y := (F.chart i).symm '' T
  have hS : IsCompact S := hT.image_of_continuousOn ((F.chart i).continuousOn_symm.mono hTi)
  have hyS : (F.chart j).symm z ∉ S := by
    rintro ⟨t, ht, he⟩
    refine hzi ⟨hz, ?_⟩
    rw [Set.mem_preimage, ← he]
    exact (F.chart i).map_target (hTi ht)
  have hopen : IsOpen ((F.chart j).target ∩ (F.chart j).symm ⁻¹' Sᶜ) :=
    (F.chart j).continuousOn_symm.isOpen_inter_preimage (F.chart j).open_target
      hS.isClosed.isOpen_compl
  filter_upwards [hopen.mem_nhds ⟨hz, hyS⟩] with w hw hwi hwT
  exact hw.2 ⟨F.transition j i w, hwT, F.symm_transition hwi⟩

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

theorem deriv_transition_transition {i j k : ι} {z : ℂ} (hjk : z ∈ F.overlap j k)
    (hji : z ∈ F.overlap j i) :
    deriv (F.transition j i) z =
      deriv (F.transition k i) (F.transition j k z) * deriv (F.transition j k) z := by
  have hev : F.transition j i =ᶠ[𝓝 z] F.transition k i ∘ F.transition j k :=
    Filter.eventually_of_mem
      (((F.isOpen_overlap j k).inter (F.isOpen_overlap j i)).mem_nhds ⟨hjk, hji⟩)
      fun w hw => (F.transition_transition hw.1).symm
  rw [hev.deriv_eq, deriv_comp z
    (F.differentiableAt_transition (F.transition_mem_overlap hjk hji))
    (F.differentiableAt_transition hjk)]

theorem contDiffAt_transition {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (F.transition i j) z :=
  (((F.differentiableOn_transition i j).contDiffOn (F.isOpen_overlap i j)
    (n := n)).restrict_scalars ℝ).contDiffAt ((F.isOpen_overlap i j).mem_nhds hz)

theorem contDiffAt_deriv_transition {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (deriv (F.transition i j)) z :=
  ((((F.differentiableOn_transition i j).deriv (F.isOpen_overlap i j)).contDiffOn
    (F.isOpen_overlap i j) (n := n)).restrict_scalars ℝ).contDiffAt
      ((F.isOpen_overlap i j).mem_nhds hz)

end HolChartFamily

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### The pushforward -/

/-- The pushforward of a coefficient `g` in the coordinates of chart `i` to the coefficient
family of a `(p, q)`-form: in chart `j` it is `g (τ z) * τ' z ^ p * conj (τ' z) ^ q` on
`overlap j i`, `τ = transition j i`, and `0` elsewhere. -/
def push (p q : ℕ) (i : ι) (g : ℂ → ℂ) : ι → ℂ → ℂ := fun j =>
  (F.overlap j i).indicator fun w =>
    g (F.transition j i w) * deriv (F.transition j i) w ^ p *
      conj (deriv (F.transition j i) w) ^ q

theorem push_of_mem (p q : ℕ) {i j : ι} (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ F.overlap j i) :
    F.push p q i g j z = g (F.transition j i z) * deriv (F.transition j i) z ^ p *
      conj (deriv (F.transition j i) z) ^ q :=
  indicator_of_mem hz _

theorem push_of_notMem (p q : ℕ) {i j : ι} (g : ℂ → ℂ) {z : ℂ} (hz : z ∉ F.overlap j i) :
    F.push p q i g j z = 0 :=
  indicator_of_notMem hz _

theorem push_zero_zero_of_mem {i j : ι} (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ F.overlap j i) :
    F.push 0 0 i g j z = g (F.transition j i z) := by
  simp [F.push_of_mem 0 0 g hz]

theorem push_add (p q : ℕ) (i : ι) (g h : ℂ → ℂ) :
    F.push p q i (g + h) = F.push p q i g + F.push p q i h := by
  funext j z
  by_cases hz : z ∈ F.overlap j i
  · simp only [Pi.add_apply, F.push_of_mem p q _ hz]; ring
  · simp [F.push_of_notMem p q _ hz]

theorem push_smul (p q : ℕ) (i : ι) (c : ℂ) (g : ℂ → ℂ) :
    F.push p q i (c • g) = c • F.push p q i g := by
  funext j z
  by_cases hz : z ∈ F.overlap j i
  · simp only [Pi.smul_apply, smul_eq_mul, F.push_of_mem p q _ hz]; ring
  · simp [F.push_of_notMem p q _ hz]

theorem push_eventuallyEq (p q : ℕ) {i j : ι} (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ F.overlap j i) :
    F.push p q i g j =ᶠ[𝓝 z] fun w => g (F.transition j i w) * deriv (F.transition j i) w ^ p *
      conj (deriv (F.transition j i) w) ^ q :=
  Filter.eventually_of_mem ((F.isOpen_overlap j i).mem_nhds hz) fun _ hw => F.push_of_mem p q g hw

/-- A coefficient with compact support in the target of chart `i` pushes to a coefficient that
vanishes near every point of `target j \ overlap j i`. -/
theorem push_eventuallyEq_zero [T2Space Y] (p q : ℕ) {i j : ι} {g : ℂ → ℂ}
    (hg : HasCompactSupport g) (hgi : tsupport g ⊆ (F.chart i).target) {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzi : z ∉ F.overlap j i) :
    F.push p q i g j =ᶠ[𝓝 z] 0 := by
  filter_upwards [F.eventually_transition_notMem hg hgi hz hzi] with w hw
  by_cases hwi : w ∈ F.overlap j i
  · rw [F.push_of_mem p q g hwi, image_eq_zero_of_notMem_tsupport (hw hwi)]
    simp
  · simp [F.push_of_notMem p q g hwi]

/-- On the target of chart `i` itself, the pushed coefficient is the original one. -/
theorem push_self_of_mem {p q : ℕ} {i : ι} (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ (F.chart i).target)
    (hd : deriv (F.transition i i) z = 1) : F.push p q i g i z = g z := by
  rw [F.push_of_mem p q g (F.self_mem_overlap hz), F.transition_self hz, hd]
  simp

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- **The transformation law** of pushed coefficients. -/
theorem push_mem (p q : ℕ) (i : ι) (g : ℂ → ℂ) : F.push p q i g ∈ F.formSpace p q := by
  intro j k z hz
  by_cases hji : z ∈ F.overlap j i
  · have hki := F.transition_mem_overlap hz hji
    rw [F.push_of_mem p q g hji, F.push_of_mem p q g hki, F.transition_transition hz,
      F.deriv_transition_transition hz hji, map_mul, mul_pow, mul_pow]
    ring
  · have hki : F.transition j k z ∉ F.overlap k i := fun h =>
      hji (F.mem_overlap_of_transition_mem hz h)
    rw [F.push_of_notMem p q g hji, F.push_of_notMem p q g hki]
    simp

/-- The pushed coefficient family as a form. -/
def pushForm (p q : ℕ) (i : ι) (g : ℂ → ℂ) : F.formSpace p q :=
  ⟨F.push p q i g, F.push_mem p q i g⟩

theorem contDiffAt_push_of_mem (p q : ℕ) {i j : ι} {g : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ F.overlap j i) {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g (F.transition j i z)) :
    ContDiffAt ℝ n (F.push p q i g j) z := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (F.push_eventuallyEq p q g hz)
  have hτ : ContDiffAt ℝ n (F.transition j i) z := F.contDiffAt_transition hz
  have hτ' : ContDiffAt ℝ n (deriv (F.transition j i)) z := F.contDiffAt_deriv_transition hz
  exact ((hg.comp z hτ).mul (hτ'.pow p)).mul
    ((conjCLE.contDiff.contDiffAt.comp z hτ').pow q)

/-- **Smoothness of pushed coefficients.** -/
theorem contDiffOn_push [T2Space Y] (p q : ℕ) {i : ι} {g : ℂ → ℂ} (hg : HasCompactSupport g)
    (hgi : tsupport g ⊆ (F.chart i).target) {n : WithTop ℕ∞}
    (hgs : ContDiffOn ℝ n g (F.chart i).target) (j : ι) :
    ContDiffOn ℝ n (F.push p q i g j) (F.chart j).target := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hzi : z ∈ F.overlap j i
  · exact F.contDiffAt_push_of_mem p q hzi
      (hgs.contDiffAt ((F.chart i).open_target.mem_nhds (F.transition_mem_target hzi)))
  · exact (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      (F.push_eventuallyEq_zero p q hg hgi hz hzi)

theorem push_mem_smoothFormSpace [T2Space Y] (p q : ℕ) {i : ι} {g : ℂ → ℂ}
    (hg : HasCompactSupport g) (hgi : tsupport g ⊆ (F.chart i).target)
    (hgs : ContDiffOn ℝ ∞ g (F.chart i).target) : F.push p q i g ∈ F.smoothFormSpace p q :=
  ⟨F.push_mem p q i g, F.contDiffOn_push p q hg hgi hgs⟩

theorem differentiableAt_push [T2Space Y] (p q : ℕ) {i j : ι} {g : ℂ → ℂ}
    (hg : HasCompactSupport g) (hgi : tsupport g ⊆ (F.chart i).target) {z : ℂ}
    (hz : z ∈ (F.chart j).target)
    (hgd : z ∈ F.overlap j i → DifferentiableAt ℝ g (F.transition j i z)) :
    DifferentiableAt ℝ (F.push p q i g j) z := by
  by_cases hzi : z ∈ F.overlap j i
  · refine DifferentiableAt.congr_of_eventuallyEq ?_ (F.push_eventuallyEq p q g hzi)
    have hτ := (F.differentiableAt_transition hzi).restrictScalars ℝ
    have hτ' := (F.differentiableAt_deriv_transition hzi).restrictScalars ℝ
    exact (((hgd hzi).comp z hτ).mul (hτ'.pow p)).mul
      ((conjCLE.differentiable.differentiableAt.comp z hτ').pow q)
  · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      (F.push_eventuallyEq_zero p q hg hgi hz hzi)

/-- **`∂̄` commutes with the pushforward** of functions: `∂̄ (push₀₀ g) = push₀₁ (∂̄ g)`. -/
theorem dzbar_push [T2Space Y] {i j : ι} {g : ℂ → ℂ} (hg : HasCompactSupport g)
    (hgi : tsupport g ⊆ (F.chart i).target) {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hgd : z ∈ F.overlap j i → DifferentiableAt ℝ g (F.transition j i z)) :
    dzbar (F.push 0 0 i g j) z = F.push 0 1 i (dzbar g) j z := by
  by_cases hzi : z ∈ F.overlap j i
  · have hev : F.push 0 0 i g j =ᶠ[𝓝 z] g ∘ F.transition j i := by
      filter_upwards [F.push_eventuallyEq 0 0 g hzi] with w hw
      simp [hw]
    rw [dzbar_congr hev, dzbar_comp (hgd hzi) (F.differentiableAt_transition hzi),
      F.push_of_mem 0 1 _ hzi]
    ring
  · rw [dzbar_congr (F.push_eventuallyEq_zero 0 0 hg hgi hz hzi), F.push_of_notMem 0 1 _ hzi]
    simp [dzbar]

/-- **`∂` commutes with the pushforward** of `(0,1)`-coefficients:
`∂ (push₀₁ g) = push₁₁ (∂ g)`. -/
theorem dz_push [T2Space Y] {i j : ι} {g : ℂ → ℂ} (hg : HasCompactSupport g)
    (hgi : tsupport g ⊆ (F.chart i).target) {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hgd : z ∈ F.overlap j i → DifferentiableAt ℝ g (F.transition j i z)) :
    dz (F.push 0 1 i g j) z = F.push 1 1 i (dz g) j z := by
  by_cases hzi : z ∈ F.overlap j i
  · have hev : F.push 0 1 i g j =ᶠ[𝓝 z] fun w =>
        (g ∘ F.transition j i) w * conj (deriv (F.transition j i) w) := by
      filter_upwards [F.push_eventuallyEq 0 1 g hzi] with w hw
      simp [hw]
    have hT := F.differentiableAt_transition hzi
    have hdT := F.differentiableAt_deriv_transition hzi
    have hc : DifferentiableAt ℝ (g ∘ F.transition j i) z :=
      (hgd hzi).comp z (hT.restrictScalars ℝ)
    have hcj : DifferentiableAt ℝ (fun w => conj (deriv (F.transition j i) w)) z :=
      (hasFDerivAt_conj_comp hdT).differentiableAt
    rw [dz_congr hev, dz_mul hc hcj, dz_conj_comp hdT, dz_comp (hgd hzi) hT,
      F.push_of_mem 1 1 _ hzi]
    simp only [Function.comp_apply]
    ring
  · rw [dz_congr (F.push_eventuallyEq_zero 0 1 hg hgi hz hzi), F.push_of_notMem 1 1 _ hzi]
    simp [dz]

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.push_mem
#print axioms PLaplaceGenus.HolChartFamily.push_eventuallyEq_zero
#print axioms PLaplaceGenus.HolChartFamily.contDiffOn_push
#print axioms PLaplaceGenus.HolChartFamily.push_mem_smoothFormSpace
#print axioms PLaplaceGenus.HolChartFamily.differentiableAt_push
#print axioms PLaplaceGenus.HolChartFamily.dzbar_push
#print axioms PLaplaceGenus.HolChartFamily.dz_push
