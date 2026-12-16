import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Complex.Basic

/-!
# Fibrewise Stone–Weierstrass over a planar base

Let `K` be a compact Hausdorff space, `π : K → ℂ` continuous and `A` a complex subalgebra of
`C(K, ℂ)`. Suppose that

* every `g ∘ π`, `g : ℂ → ℂ` continuous, lies in the uniform closure of `A` (the closure is a
  module over the continuous functions of the base);
* every fibre `π⁻¹ {w}` is finite, and `A` separates the points of each fibre.

Then `A` is dense in `C(K, ℂ)` (`topologicalClosure_eq_top_of_fiber`). The proof is a partition
of unity on the compact base `π K` (`mem_topologicalClosure_of_fiberwise`) together with exact
Lagrange interpolation on each finite fibre (`exists_mem_eqOn_of_finite`).

This is the lifting step of the Runge–Mergelyan input over a branched covering
`F : S → ℂ`: density of polynomials on a planar set `L` plus holomorphic functions separating the
points of the fibres of `F` give density of holomorphic restrictions on `F⁻¹ L`.
-/

noncomputable section
open Set Function Filter Topology

namespace PLaplaceGenus.GNIntegrate.RungeFiber

variable {K : Type*} [TopologicalSpace K]

/-- **An indicator on a finite set.** If `A` separates the points of the finite set `T ∪ {p}`,
some `e ∈ A` has `e p = 1` and vanishes on `T ∖ {p}`. -/
theorem exists_mem_indicator (A : Subalgebra ℂ C(K, ℂ)) (p : K) (T : Finset K)
    (hsep : ∀ q ∈ T, q ≠ p → ∃ a ∈ A, a p ≠ a q) :
    ∃ e ∈ A, e p = 1 ∧ ∀ q ∈ T, q ≠ p → e q = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, by simp, by simp⟩
  | insert q T hqT ih =>
    obtain ⟨e, heA, hep, heT⟩ := ih fun r hr hrp => hsep r (Finset.mem_insert_of_mem hr) hrp
    by_cases hqp : q = p
    · refine ⟨e, heA, hep, fun r hr hrp => ?_⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact absurd hqp hrp
      · exact heT r hr hrp
    · obtain ⟨a, haA, hapq⟩ := hsep q (Finset.mem_insert_self q T) hqp
      have hne : a p - a q ≠ 0 := sub_ne_zero.2 hapq
      refine ⟨e * (a - algebraMap ℂ C(K, ℂ) (a q)) * algebraMap ℂ C(K, ℂ) (a p - a q)⁻¹,
        A.mul_mem (A.mul_mem heA (A.sub_mem haA (A.algebraMap_mem _))) (A.algebraMap_mem _),
        ?_, fun r hr hrp => ?_⟩
      · simp [hep, hne]
      · rcases Finset.mem_insert.1 hr with rfl | hr
        · simp
        · simp [heT r hr hrp]

/-- **Lagrange interpolation in a subalgebra.** If `A` separates the points of a finite set `s`,
every function on `s` is the restriction of an element of `A`. -/
theorem exists_mem_eqOn_of_finite (A : Subalgebra ℂ C(K, ℂ)) {s : Set K} (hs : s.Finite)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ a ∈ A, a x ≠ a y) (f : K → ℂ) :
    ∃ a ∈ A, ∀ x ∈ s, a x = f x := by
  classical
  have ind : ∀ p ∈ s, ∃ e ∈ A, e p = 1 ∧ ∀ q ∈ hs.toFinset, q ≠ p → e q = 0 := fun p hp =>
    exists_mem_indicator A p hs.toFinset fun q hq hqp =>
      hsep p hp q (hs.mem_toFinset.1 hq) (Ne.symm hqp)
  choose! e heA he1 he0 using ind
  refine ⟨∑ p ∈ hs.toFinset, f p • e p,
    A.sum_mem fun p hp => A.smul_mem (heA p (hs.mem_toFinset.1 hp)) _, fun x hx => ?_⟩
  rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single x]
  · simp [he1 x hx]
  · intro p hp hpx
    simp [he0 p (hs.mem_toFinset.1 hp) x (hs.mem_toFinset.2 hx) (Ne.symm hpx)]
  · intro hx'
    exact absurd (hs.mem_toFinset.2 hx) hx'

variable [CompactSpace K]

/-- **Fibrewise approximation.** Let `π : K → ℂ` be continuous on a compact space and `A` a
complex subalgebra of `C(K, ℂ)` whose closure contains every `g ∘ π`. If `f` can be approximated
by elements of `A` on each fibre of `π`, then `f` lies in the closure of `A`. -/
theorem mem_topologicalClosure_of_fiberwise (A : Subalgebra ℂ C(K, ℂ)) (π : C(K, ℂ))
    (hbase : ∀ g : C(ℂ, ℂ), g.comp π ∈ A.topologicalClosure) (f : C(K, ℂ))
    (hloc : ∀ w : ℂ, ∀ ε > 0, ∃ a ∈ A, ∀ x, π x = w → ‖a x - f x‖ < ε) :
    f ∈ A.topologicalClosure := by
  classical
  set B := A.topologicalClosure
  have hBc : IsClosed (B : Set C(K, ℂ)) := A.isClosed_topologicalClosure
  show f ∈ (B : Set C(K, ℂ))
  rw [← hBc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  choose a haA ha using fun w : ℂ => hloc w δ hδ0
  set U : ℂ → Set K := fun w => {x | ‖a w x - f x‖ < δ}
  have hUo : ∀ w, IsOpen (U w) := fun w =>
    isOpen_lt (continuous_norm.comp ((a w).continuous.sub f.continuous)) continuous_const
  set V : ℂ → Set ℂ := fun w => (π '' (U w)ᶜ)ᶜ
  have hVo : ∀ w, IsOpen (V w) := fun w =>
    (((hUo w).isClosed_compl.isCompact).image π.continuous).isClosed.isOpen_compl
  have hVU : ∀ w x, π x ∈ V w → x ∈ U w := fun w x hx => by
    by_contra h
    exact hx ⟨x, h, rfl⟩
  have hwV : ∀ w, w ∈ V w := fun w => by
    rintro ⟨x, hx, hxw⟩
    exact hx (ha w x hxw)
  set s : Set ℂ := range π
  have hsc : IsCompact s := isCompact_range π.continuous
  obtain ⟨t, ht⟩ := hsc.elim_finite_subcover V hVo fun z _ => mem_iUnion.2 ⟨z, hwV z⟩
  have hcov : s ⊆ ⋃ i : t, V i := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion.2 ⟨⟨w, hw⟩, hzw⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hsc.isClosed (fun i : t => V i)
    (fun i => hVo i) hcov
  let g : t → C(ℂ, ℂ) := fun i => ⟨fun z => ((ρ i z : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (ρ i).continuous⟩
  refine ⟨∑ i, (g i).comp π * a i, B.sum_mem fun i _ =>
    B.mul_mem (hbase (g i)) (A.le_topologicalClosure (haA i)), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ hδ0.le).2 fun x => ?_) (by linarith)
  have hsum : ∑ i, ρ i (π x) = 1 := by
    rw [← ρ.sum_eq_one (mem_range_self x), finsum_eq_sum_of_fintype]
  have hfx : f x = ∑ i, ((ρ i (π x) : ℝ) : ℂ) * f x := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
  have hval : (f - ∑ i, (g i).comp π * a i) x =
      ∑ i, ((ρ i (π x) : ℝ) : ℂ) * (f x - a i x) := by
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.mul_apply, ContinuousMap.comp_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← hfx]
    rfl
  rw [hval]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖((ρ i (π x) : ℝ) : ℂ) * (f x - a i x)‖ ≤ ∑ i, ρ i (π x) * δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg i _)]
        by_cases h0 : ρ i (π x) = 0
        · simp [h0]
        · refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i _)
          have hx : x ∈ U i := hVU i x (hρ i (subset_tsupport _ h0))
          rw [norm_sub_rev]
          exact hx.le
    _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]

variable [T2Space K]

/-- **Fibrewise Stone–Weierstrass over a planar base.** Let `π : K → ℂ` be continuous on a
compact Hausdorff space, with finite fibres. If a complex subalgebra `A ⊆ C(K, ℂ)` separates the
points of every fibre and its closure contains every `g ∘ π`, then `A` is dense. -/
theorem topologicalClosure_eq_top_of_fiber (A : Subalgebra ℂ C(K, ℂ)) (π : C(K, ℂ))
    (hbase : ∀ g : C(ℂ, ℂ), g.comp π ∈ A.topologicalClosure)
    (hfin : ∀ w : ℂ, (π ⁻¹' {w}).Finite)
    (hsep : ∀ x y, π x = π y → x ≠ y → ∃ a ∈ A, a x ≠ a y) :
    A.topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine mem_topologicalClosure_of_fiberwise A π hbase f fun w ε hε => ?_
  obtain ⟨a, haA, ha⟩ := exists_mem_eqOn_of_finite A (hfin w)
    (fun x hx y hy hxy => hsep x y (hx.trans hy.symm) hxy) f
  exact ⟨a, haA, fun x hx => by rw [ha x hx, sub_self, norm_zero]; exact hε⟩

end PLaplaceGenus.GNIntegrate.RungeFiber

#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.exists_mem_indicator
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.exists_mem_eqOn_of_finite
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.mem_topologicalClosure_of_fiberwise
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.topologicalClosure_eq_top_of_fiber
