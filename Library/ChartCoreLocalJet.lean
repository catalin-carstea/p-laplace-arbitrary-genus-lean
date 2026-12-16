import ClosedHolderJets
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Topology.MetricSpace.Holder

noncomputable section

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

open Filter Metric Set TauCeti
open scoped BoundedContinuousFunction NNReal ContDiff Topology

namespace PLaplaceGenus.DirichletHolder

/-- A continuous function on a compact metric space with local Hölder
estimates of one exponent has a global estimate of that exponent. -/
theorem exists_holderWith_of_compact_local {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} (f : X →ᵇ Y)
    (hloc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ C, HolderOnWith C α f V) :
    ∃ C, HolderWith C α f := by
  classical
  choose V hV hself C hC using hloc
  have hcover : (univ : Set X) ⊆ ⋃ x, V x := fun x _ => mem_iUnion.mpr ⟨x, hself x⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  let B : ℝ≥0 := ∑ i ∈ S, C i
  have hS' : (univ : Set X) ⊆ ⋃ i : S, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨hiS, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiS⟩, hix⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun i : S => hV i) hS'
  let A : ℝ := (2 * ‖f‖) / δ ^ (α : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨B + A.toNNReal, ?_⟩
  rw [← holderOnWith_univ]
  apply HolderOnWith.of_dist_le
  intro x _ y _
  by_cases hxy : dist x y < δ
  · obtain ⟨i, hi⟩ := hball x (mem_univ x)
    have hx : x ∈ V i := hi (mem_ball_self hδ)
    have hy : y ∈ V i := hi (by simpa only [mem_ball, dist_comm] using hxy)
    have hC' : C i ≤ B := Finset.single_le_sum (fun _ _ => by positivity) i.property
    exact ((hC i).mono_const (hC'.trans (le_self_add ..))).dist_le hx hy
  · have hdist : dist (f x) (f y) ≤ 2 * ‖f‖ :=
      (dist_le_norm_add_norm _ _).trans ((add_le_add (f.norm_coe_le_norm x)
        (f.norm_coe_le_norm y)).trans_eq (two_mul _).symm)
    have hpow : δ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_le_rpow hδ.le (le_of_not_gt hxy) α.coe_nonneg
    have hδpow : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
    have hmul : 2 * ‖f‖ = A * δ ^ (α : ℝ) := by
      unfold A
      exact (div_mul_cancel₀ _ hδpow.ne').symm
    calc
      _ ≤ A * δ ^ (α : ℝ) := hdist.trans_eq hmul
      _ ≤ A * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow hA
      _ ≤ ((B + A.toNNReal : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        rw [NNReal.coe_add, Real.coe_toNNReal _ hA]
        exact le_add_of_nonneg_left B.coe_nonneg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a compact core, local one-sided Hölder estimates of the second
within-derivative give a single closed chart jet. -/
theorem exists_dirichletGraph_of_local_contDiffOn_two
    {K : Set E} (hK : IsCompact K) (hKU : UniqueDiffOn ℝ K)
    {α : ℝ≥0} {f : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ContDiffOn ℝ 2 f (K ∩ V) ∧ ∃ C : ℝ≥0,
      HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ f (K ∩ V)) (K ∩ V)) (K ∩ V)) :
    ∃ j : dirichletGraph (F := ℝ) α K (interior K) ∅,
      ∀ x : K, j.val.1 x = f x := by
  let G := fderivWithin ℝ f K
  let H := fderivWithin ℝ G K
  have hcd : ContDiffOn ℝ 2 f K := by
    intro x hx
    obtain ⟨V, hV, hxV, hv, _⟩ := hlocal x hx
    exact (contDiffWithinAt_inter (hV.mem_nhds hxV)).mp (hv x ⟨hx, hxV⟩)
  have hG : ContDiffOn ℝ 1 G K := hcd.fderivWithin hKU (by norm_num)
  have hH : ContDiffOn ℝ 0 H K := hG.fderivWithin hKU (by norm_num)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f₀ : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun x => f x, hcd.continuousOn.domRestrict⟩
  let f₁ : K →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => G x, hG.continuousOn.domRestrict⟩
  let f₂ : K →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => H x, hH.continuousOn.domRestrict⟩
  have hHolder : ∀ x : K, ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∃ C, HolderOnWith C α f₂ U := by
    intro x
    obtain ⟨V, hV, hxV, hv, C, hC⟩ := hlocal x x.property
    let U : Set K := Subtype.val ⁻¹' V
    have hEg : EqOn (fderivWithin ℝ f (K ∩ V)) G (K ∩ V) := fun q hq =>
      fderivWithin_inter (hV.mem_nhds hq.2)
    have hEq : EqOn (fderivWithin ℝ (fderivWithin ℝ f (K ∩ V)) (K ∩ V)) H (K ∩ V) := by
      intro q hq
      rw [fderivWithin_congr hEg (hEg hq), fderivWithin_inter (hV.mem_nhds hq.2)]
    refine ⟨U, hV.preimage continuous_subtype_val, hxV, C, ?_⟩
    intro x hx y hy
    have hx' : (x : E) ∈ K ∩ V := ⟨x.property, hx⟩
    have hy' : (y : E) ∈ K ∩ V := ⟨y.property, hy⟩
    change edist (H x) (H y) ≤ _
    rw [← hEq hx', ← hEq hy']
    exact hC x hx' y hy'
  obtain ⟨C₂, hC₂⟩ := exists_holderWith_of_compact_local
    (X := K) (Y := E →L[ℝ] E →L[ℝ] ℝ) (α := α) f₂ hHolder
  let f₂H : HolderSpace α K (E →L[ℝ] E →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction f₂ ⟨C₂, hC₂⟩
  refine ⟨⟨(f₀, f₁, f₂H), ?_, ?_, by simp⟩, fun _ => rfl⟩
  · intro x hx
    have hxK : x ∈ K := interior_subset hx
    have hn := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    rw [domainRead_of_mem _ _ hxK]
    exact ((hcd.differentiableOn (by norm_num) x hxK).hasFDerivWithinAt.hasFDerivAt hn).congr_of_eventuallyEq
      (mem_of_superset hn fun _ hy => domainRead_of_mem K f₀ hy)
  · intro x hx
    have hxK : x ∈ K := interior_subset hx
    have hn := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    rw [domainRead_of_mem _ _ hxK]
    exact ((hG.differentiableOn (by norm_num) x hxK).hasFDerivWithinAt.hasFDerivAt hn).congr_of_eventuallyEq
      (mem_of_superset hn fun _ hy => domainRead_of_mem K f₁ hy)

#print axioms exists_holderWith_of_compact_local
#print axioms exists_dirichletGraph_of_local_contDiffOn_two

end PLaplaceGenus.DirichletHolder
