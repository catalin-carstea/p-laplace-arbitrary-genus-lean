import GNP5RungeFiber

/-!
# Polynomial density on planar sets lying in a real level set of a polynomial

`PolyDense L` says that complex polynomials approximate every continuous function uniformly on
`L ⊆ ℂ` (for compact `L` this is `P(L) = C(L)`, the conclusion of Mergelyan's theorem).

* `polyDense_of_subset_real`: compact subsets of the real line (Weierstrass).
* `polyDense_of_image`: if `q` is a nonconstant polynomial and `PolyDense (q L)`, then
  `PolyDense L` (fibrewise Stone–Weierstrass, `RungeFiber.topologicalClosure_eq_top_of_fiber`,
  with base map `q`, finite fibres and `z` separating them).
* `polyDense_of_subset_preimage_real`: every compact `L` on which a nonconstant polynomial is
  real-valued. This covers segments (`polyDense_segment`), and stars whose rays from the centre
  `c` point in directions `e^{ikπ/N}` (`polyDense_of_pow_im_eq_zero`, with `q = (z - c)^N`).

A general planar star `⋃_{c ∈ s} [c₀, c]` with arbitrary directions is not covered by this
method (no polynomial is real on lines through `c₀` in directions that are not commensurable
with `π`); it is covered by Hartogs–Rosenthal in `GNP5RungeHartogs` / `GNP5RungeStar`.
-/

noncomputable section
open Set Function Filter Topology Polynomial

namespace PLaplaceGenus.GNIntegrate.RungeFiber

/-- **Polynomial density on a planar set.** Every continuous function is a uniform limit of
complex polynomials on `L`. -/
def PolyDense (L : Set ℂ) : Prop :=
  ∀ g : ℂ → ℂ, Continuous g → ∀ ε > 0, ∃ P : ℂ[X], ∀ z ∈ L, ‖P.eval z - g z‖ < ε

theorem PolyDense.mono {L L' : Set ℂ} (h : PolyDense L) (hL : L' ⊆ L) : PolyDense L' :=
  fun g hg ε hε => (h g hg ε hε).imp fun _ hP z hz => hP z (hL hz)

/-- **Weierstrass on the real line.** Compact subsets of `ℝ ⊆ ℂ` have polynomial density. -/
theorem polyDense_of_subset_real {L : Set ℂ} (hL : IsCompact L) (hR : ∀ z ∈ L, z.im = 0) :
    PolyDense L := by
  intro g hg ε hε
  obtain ⟨R, hR'⟩ := hL.isBounded.exists_norm_le
  let u : C(Icc (-R) R, ℝ) := ⟨fun t => (g (t.1 : ℂ)).re,
    Complex.continuous_re.comp (hg.comp (Complex.continuous_ofReal.comp continuous_subtype_val))⟩
  let v : C(Icc (-R) R, ℝ) := ⟨fun t => (g (t.1 : ℂ)).im,
    Complex.continuous_im.comp (hg.comp (Complex.continuous_ofReal.comp continuous_subtype_val))⟩
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_continuousMap (-R) R u (ε / 2) (by positivity)
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_continuousMap (-R) R v (ε / 2) (by positivity)
  refine ⟨p₁.map Complex.ofRealHom + C Complex.I * p₂.map Complex.ofRealHom, fun z hz => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t := ⟨z.re, Complex.ext (by simp) (by simp [hR z hz])⟩
  have hzI : t ∈ Icc (-R) R := by
    have := hR' _ hz
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have e₁ := ContinuousMap.norm_coe_le_norm (p₁.toContinuousMapOn (Icc (-R) R) - u) ⟨t, hzI⟩
  have e₂ := ContinuousMap.norm_coe_le_norm (p₂.toContinuousMapOn (Icc (-R) R) - v) ⟨t, hzI⟩
  simp only [ContinuousMap.sub_apply, toContinuousMapOn_apply, toContinuousMap_apply,
    Real.norm_eq_abs] at e₁ e₂
  have hev : (p₁.map Complex.ofRealHom + C Complex.I * p₂.map Complex.ofRealHom).eval (t : ℂ) -
      g t = ((p₁.eval t - u ⟨t, hzI⟩ : ℝ) : ℂ) +
        Complex.I * ((p₂.eval t - v ⟨t, hzI⟩ : ℝ) : ℂ) := by
    have hcast : (t : ℂ) = Complex.ofRealHom t := rfl
    rw [eval_add, eval_mul, eval_C, eval_map, eval_map, hcast, eval₂_at_apply, eval₂_at_apply]
    have hg' : g (Complex.ofRealHom t) = ((g t).re : ℂ) + (g t).im * Complex.I :=
      (Complex.re_add_im _).symm
    simp only [u, v, ContinuousMap.coe_mk, Complex.ofRealHom_eq_coe, Complex.ofReal_sub]
    simp only [Complex.ofRealHom_eq_coe] at hg'
    linear_combination (-1 : ℂ) * hg'
  rw [hev]
  calc ‖((p₁.eval t - u ⟨t, hzI⟩ : ℝ) : ℂ) +
        Complex.I * ((p₂.eval t - v ⟨t, hzI⟩ : ℝ) : ℂ)‖
      ≤ |p₁.eval t - u ⟨t, hzI⟩| + |p₂.eval t - v ⟨t, hzI⟩| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt e₁ hp₁) (lt_of_le_of_lt e₂ hp₂)
    _ = ε := add_halves ε

/-- **Pulling polynomial density back along a nonconstant polynomial.** -/
theorem polyDense_of_image {L : Set ℂ} (hL : IsCompact L) (q : ℂ[X]) (hq : 0 < q.natDegree)
    (h : PolyDense (q.eval '' L)) : PolyDense L := by
  classical
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  set A : Subalgebra ℂ C(L, ℂ) := polynomialFunctions L
  have hmem : ∀ p : ℂ[X], p.toContinuousMapOn L ∈ A := fun p => by
    show p.toContinuousMapOn L ∈ (A : Set C(L, ℂ))
    rw [polynomialFunctions_coe]
    exact ⟨p, rfl⟩
  set π : C(L, ℂ) := q.toContinuousMapOn L
  have hπ : ∀ z : L, π z = q.eval z.1 := fun z => rfl
  have hbase : ∀ g : C(ℂ, ℂ), g.comp π ∈ A.topologicalClosure := by
    intro g
    have hBc : IsClosed (A.topologicalClosure : Set C(L, ℂ)) := A.isClosed_topologicalClosure
    show g.comp π ∈ (A.topologicalClosure : Set C(L, ℂ))
    rw [← hBc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨P, hP⟩ := h g g.continuous (ε / 2) (by positivity)
    refine ⟨(P.comp q).toContinuousMapOn L, A.le_topologicalClosure (hmem _), ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (b := ε / 2)
      ((ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_) (half_lt_self hε)
    simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, hπ, toContinuousMapOn_apply,
      toContinuousMap_apply, eval_comp]
    rw [norm_sub_rev]
    exact (hP _ ⟨z.1, z.2, rfl⟩).le
  have hfin : ∀ w : ℂ, (π ⁻¹' {w}).Finite := by
    intro w
    have hne : q - C w ≠ 0 := by
      intro h0
      have := congrArg natDegree h0
      rw [natDegree_sub_C, natDegree_zero] at this
      omega
    refine ((Polynomial.finite_setOfPred_isRoot hne).preimage
      Subtype.val_injective.injOn).subset fun z hz => ?_
    simp only [mem_preimage, mem_singleton_iff, hπ] at hz
    simp [IsRoot, hz]
  have hsep : ∀ x y : L, π x = π y → x ≠ y → ∃ a ∈ A, a x ≠ a y := fun x y _ hxy =>
    ⟨X.toContinuousMapOn L, hmem X, by simpa using fun h => hxy (Subtype.ext h)⟩
  have htop := topologicalClosure_eq_top_of_fiber A π hbase hfin hsep
  intro g hg ε hε
  have hgL : (⟨fun z : L => g z.1, hg.comp continuous_subtype_val⟩ : C(L, ℂ)) ∈
      closure (A : Set C(L, ℂ)) := by
    rw [← Subalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨a, haA, ha⟩ := Metric.mem_closure_iff.1 hgL ε hε
  have haA' : a ∈ (A : Set C(L, ℂ)) := haA
  rw [polynomialFunctions_coe] at haA'
  obtain ⟨P, rfl⟩ := haA'
  refine ⟨P, fun z hz => ?_⟩
  rw [dist_eq_norm] at ha
  have := ContinuousMap.norm_coe_le_norm (_ - _) ⟨z, hz⟩ |>.trans_lt ha
  have e : (⟨fun z : L => g z.1, hg.comp continuous_subtype_val⟩ - toContinuousMapOnAlgHom L P :
      C(L, ℂ)) ⟨z, hz⟩ = g z - P.eval z := rfl
  rwa [e, norm_sub_rev] at this

/-- **Compact sets on which a nonconstant polynomial is real.** -/
theorem polyDense_of_subset_preimage_real {L : Set ℂ} (hL : IsCompact L) (q : ℂ[X])
    (hq : 0 < q.natDegree) (hR : ∀ z ∈ L, (q.eval z).im = 0) : PolyDense L :=
  polyDense_of_image hL q hq <| polyDense_of_subset_real
    (hL.image (Polynomial.continuous q)) (by rintro _ ⟨z, hz, rfl⟩; exact hR z hz)

/-- **Segments.** -/
theorem polyDense_segment (a b : ℂ) : PolyDense (segment ℝ a b) := by
  classical
  set c : ℂ := if a = b then 1 else (b - a)⁻¹ with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]; split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero (sub_ne_zero.2 (Ne.symm h))
  have hcr : (c * (b - a)).im = 0 := by
    rw [hcdef]; split_ifs with h
    · simp [h]
    · rw [inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h))]; simp
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  refine polyDense_of_subset_preimage_real hcomp (C c * (X - C a)) (by
    rw [natDegree_C_mul hc, natDegree_X_sub_C]; exact one_pos) fun z hz => ?_
  rw [segment_eq_image'] at hz
  obtain ⟨θ, -, rfl⟩ := hz
  have : (C c * (X - C a)).eval (a + θ • (b - a)) = (θ : ℂ) * (c * (b - a)) := by
    simp only [eval_mul, eval_C, eval_sub, eval_X, add_sub_cancel_left, Complex.real_smul]
    ring
  rw [this, Complex.im_ofReal_mul, hcr, mul_zero]

/-- **Regular stars.** Compact sets on which `(z - c)^N` is real, for instance stars with centre
`c` whose rays point in directions `e^{ikπ/N}`. -/
theorem polyDense_of_pow_im_eq_zero {L : Set ℂ} (hL : IsCompact L) (c : ℂ) {N : ℕ} (hN : 0 < N)
    (hR : ∀ z ∈ L, ((z - c) ^ N).im = 0) : PolyDense L :=
  polyDense_of_subset_preimage_real hL ((X - C c) ^ N) (by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]; exact hN) (fun z hz => by simpa using hR z hz)

end PLaplaceGenus.GNIntegrate.RungeFiber

#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.PolyDense.mono
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_of_subset_real
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_of_image
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_of_subset_preimage_real
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_segment
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_of_pow_im_eq_zero
