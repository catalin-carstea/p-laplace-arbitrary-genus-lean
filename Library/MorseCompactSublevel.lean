import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation

noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace PLaplaceGenus

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [T2Space N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- A compact regular sublevel admits a Morse defining function with the
same zero sublevel and the same function on a neighborhood of its frontier. -/
theorem exists_morse_eqOn_band_of_compact_sublevel
    (f : C^∞⟮I, N; 𝓘(ℝ), ℝ⟯) {a : ℝ} (ha : 0 < a)
    (hK : IsCompact {x | f x ≤ 0})
    (hdf : ∀ x, -a < f x → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ g : C^∞⟮I, N; 𝓘(ℝ), ℝ⟯, IsMorse I g ∧
      {x | g x ≤ 0} = {x | f x ≤ 0} ∧
      EqOn g f {x | -a/2 ≤ f x} ∧ IsRegularValue I 𝓘(ℝ) g 0 := by
  let K := {x | f x ≤ 0}
  let C := {x | -a/2 ≤ f x}
  let V := {x | -a < f x}
  let U := {x | -a/2 < f x}
  have hC : IsClosed C := isClosed_le continuous_const f.contMDiff.continuous
  have hV : IsOpen V := isOpen_lt continuous_const f.contMDiff.continuous
  have hU : IsOpen U := isOpen_lt continuous_const f.contMDiff.continuous
  have hCV : C ⊆ V := by
    intro x hx
    change -a/2 ≤ f x at hx
    change -a < f x
    linarith
  have hmV : IsMorseOn I f V := isMorseOn_iff_criticalPoints.mpr ⟨f.contMDiff.contMDiffOn,
    fun x hx hcrit => (hdf x hx (mem_criticalPoints_iff_mfderiv_eq_zero.mp hcrit)).elim⟩
  have hnear := f.eventually_forall_dist_lt hK (δ := fun _ => a/4) continuous_const
    (fun _ _ => by positivity)
  obtain ⟨g, hgclose, hgm, _, hgs⟩ := f.exists_isMorseOn_hasCompactSupport_sub_compl
    hK hC (hmV.mono (inter_subset_right.trans hCV)) hnear
  have heq : EqOn g f C := by
    intro x hx
    by_contra hn
    apply hgs _ hx
    exact subset_closure (sub_ne_zero.mpr hn)
  have hEqSub : {x | g x ≤ 0} = K := by
    ext x
    change g x ≤ 0 ↔ f x ≤ 0
    by_cases hx : x ∈ C
    · rw [heq hx]
    · have hfx : f x < -a/2 := lt_of_not_ge hx
      have hgx := hgclose x (show x ∈ K by dsimp [K]; linarith)
      rw [Real.dist_eq, abs_lt] at hgx
      have hg₀ : g x ≤ 0 := by linarith [hgx.2]
      have hf₀ : f x ≤ 0 := by linarith
      simp only [hg₀, hf₀]
  have hUC : U ⊆ C := fun x hx =>
    (show -a/2 ≤ f x from le_of_lt (show -a/2 < f x from hx))
  have heqU : EqOn g f U := heq.mono hUC
  have hmU : IsMorseOn I g U :=
    (hmV.mono (hUC.trans hCV)).congr hU heqU
  have hm : IsMorse I g := by
    apply isMorseOn_univ.mp
    refine isMorseOn_iff_criticalPoints.mpr ⟨g.contMDiff.contMDiffOn, fun x _ hcrit => ?_⟩
    by_cases hx : x ∈ K
    · exact hgm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx hcrit
    · have hxU : x ∈ U := by
        change ¬ f x ≤ 0 at hx
        change -a/2 < f x
        linarith [lt_of_not_ge hx]
      exact hmU.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hxU hcrit
  refine ⟨g, hm, hEqSub, heq, fun x hx => ?_⟩
  have hxC : x ∈ C := by
    by_contra hn
    have hfx : f x < -a/2 := lt_of_not_ge hn
    have hgx := hgclose x (show x ∈ K by dsimp [K]; linarith)
    rw [Real.dist_eq, abs_lt] at hgx
    linarith [hgx.2]
  have hfx : f x = 0 := (heq hxC).symm.trans hx
  have hxU : x ∈ U := by change -a/2 < f x; rw [hfx]; linarith
  have hdEq := (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) heqU).mfderiv_eq
    (I := I) (I' := 𝓘(ℝ))
  apply isRegularPoint_iff_mvfderiv_ne_zero.mpr
  intro hz
  have hz' : mfderiv I 𝓘(ℝ) g x = 0 := mvfderiv_eq_zero_iff.mp hz
  exact hdf x (by rw [hfx]; linarith) (hdEq.symm.trans hz')

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_morse_eqOn_band_of_compact_sublevel
