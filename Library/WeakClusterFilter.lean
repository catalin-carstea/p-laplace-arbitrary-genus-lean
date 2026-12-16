import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace

open Filter NormedSpace Set
open scoped Topology

namespace PLaplaceGenus

/-- The image of a norm-closed convex set is closed for the weak topology. -/
theorem isClosed_toWeakSpace_image_of_convex {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}
    (hclosed : IsClosed S) (hconvex : Convex ℝ S) :
    IsClosed (toWeakSpace ℝ V '' S) := by
  have heq := hconvex.toWeakSpace_closure ℝ
  rw [hclosed.closure_eq] at heq
  rw [heq]
  exact isClosed_closure

/-- An eventually norm-bounded family in a reflexive space has a weak limit
along a nontrivial refinement of the original filter. -/
theorem exists_weak_tendsto_subfilter_of_reflexive
    {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (href : Function.Surjective (inclusionInDoubleDual ℝ V))
    {l : Filter I} [NeBot l] (f : I → V) {R : ℝ}
    (hbound : ∀ᶠ i in l, ‖f i‖ ≤ R) :
    ∃ (v : V) (l' : Filter I), l' ≤ l ∧ l'.NeBot ∧
      Tendsto (toWeakSpace ℝ V ∘ f) l' (𝓝 (toWeakSpace ℝ V v)) := by
  let e := toWeakSpace ℝ V
  let F := e ∘ f
  let ball := Metric.closedBall (0 : V) R
  let S : Set (WeakSpace ℝ V) := e '' ball
  have hweak_surj : Function.Surjective (inclusionInDoubleDualWeak ℝ V) := by
    intro L
    obtain ⟨v, hv⟩ := href L.toStrongDual
    refine ⟨e v, ?_⟩
    change StrongDual.toWeakDual (inclusionInDoubleDual ℝ V v) = L
    rw [hv, WeakDual.toWeakDual_toStrongDual]
  have hbounded : Bornology.IsBounded (e ⁻¹' S) := by
    simpa only [S, preimage_image_eq _ e.injective] using Metric.isBounded_closedBall (x := (0 : V)) (r := R)
  have hclosed : IsClosed S :=
    isClosed_toWeakSpace_image_of_convex Metric.isClosed_closedBall (convex_closedBall _ _)
  have hcompact : IsCompact S := by
    have h := isCompact_closure_of_isBounded ℝ V S hbounded
      (fun x _ => hweak_surj x)
    simpa only [hclosed.closure_eq] using h
  have hmem : ∀ᶠ i in l, F i ∈ S :=
    hbound.mono fun i hi => ⟨f i, by simpa [ball] using hi, rfl⟩
  obtain ⟨w, _, hw⟩ := hcompact.exists_mapClusterPt (le_principal_iff.mpr hmem)
  let l' := l ⊓ comap F (𝓝 w)
  have hne : l'.NeBot := neBot_inf_comap_iff_map.mpr (by
    change (𝓝 w ⊓ map F l).NeBot at hw
    simpa only [inf_comm] using hw)
  refine ⟨e.symm w, l', inf_le_left, hne, ?_⟩
  change Tendsto F l' (𝓝 (e (e.symm w)))
  rw [e.apply_symm_apply]
  exact tendsto_iff_comap.mpr inf_le_right

/-- Any eventual closed convex constraint passes to a weak limit. -/
theorem mem_of_weak_tendsto_of_isClosed_convex
    {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter I} [NeBot l] {f : I → V} {v : V}
    (h : Tendsto (toWeakSpace ℝ V ∘ f) l (𝓝 (toWeakSpace ℝ V v)))
    {S : Set V} (hclosed : IsClosed S) (hconvex : Convex ℝ S)
    (hmem : ∀ᶠ i in l, f i ∈ S) : v ∈ S := by
  have he := (isClosed_toWeakSpace_image_of_convex hclosed hconvex).mem_of_tendsto h
    (hmem.mono fun i hi => mem_image_of_mem _ hi)
  obtain ⟨x, hx, hxe⟩ := he
  exact (toWeakSpace ℝ V).injective hxe ▸ hx

/-- The prescribed trace passes to a weak limit of competitors. -/
theorem trace_eq_of_weak_tendsto
    {I V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter I} [NeBot l] {f : I → V} {v : V}
    (h : Tendsto (toWeakSpace ℝ V ∘ f) l (𝓝 (toWeakSpace ℝ V v)))
    (T : V →L[ℝ] Y) (y : Y) (htrace : ∀ᶠ i in l, T (f i) = y) :
    T v = y := by
  have hclosed : IsClosed (T ⁻¹' ({y} : Set Y)) := isClosed_singleton.preimage T.continuous
  have hconvex : Convex ℝ (T ⁻¹' ({y} : Set Y)) :=
    (convex_singleton y).linear_preimage T.toLinearMap
  exact mem_of_weak_tendsto_of_isClosed_convex h hclosed hconvex htrace

/-- Continuous linear functionals converge on a weakly convergent family. -/
theorem tendsto_strongDual_apply_of_weak_tendsto
    {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter I} {f : I → V} {v : V}
    (h : Tendsto (toWeakSpace ℝ V ∘ f) l (𝓝 (toWeakSpace ℝ V v)))
    (J : StrongDual ℝ V) :
    Tendsto (fun i => J (f i)) l (𝓝 (J v)) :=
  ((WeakBilin.eval_continuous (topDualPairing ℝ V).flip J).tendsto _).comp h

/-- Continuous linear maps preserve weak convergence. -/
theorem weak_tendsto_clm_comp
    {I V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter I} {f : I → V} {v : V}
    (h : Tendsto (toWeakSpace ℝ V ∘ f) l (𝓝 (toWeakSpace ℝ V v)))
    (T : V →L[ℝ] Y) :
    Tendsto (toWeakSpace ℝ Y ∘ T ∘ f) l (𝓝 (toWeakSpace ℝ Y (T v))) := by
  let G (w : WeakSpace ℝ V) : WeakSpace ℝ Y :=
    toWeakSpace ℝ Y (T ((toWeakSpace ℝ V).symm w))
  have hG : Continuous G := WeakBilin.continuous_of_continuous_eval _ fun J =>
    WeakBilin.eval_continuous (topDualPairing ℝ V).flip (J.comp T)
  exact (hG.tendsto _).comp h

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weak_tendsto_subfilter_of_reflexive
#print axioms PLaplaceGenus.mem_of_weak_tendsto_of_isClosed_convex
#print axioms PLaplaceGenus.trace_eq_of_weak_tendsto

#print axioms PLaplaceGenus.tendsto_strongDual_apply_of_weak_tendsto
#print axioms PLaplaceGenus.weak_tendsto_clm_comp
