import SurfaceJetQuantitativeRead
import SurfaceMetricCoefficientExt
import Proof.Geometry

/-!
# Theorem 1.4 glue: the reference Hölder norms versus the development's norms

* The reference definitions `holderNormWithin`, `atlasHolderNorm`, `atlasMetricHolderDist`
  are imported from `Proof.Geometry`.
* `holderNormWithin_two_le`: a `C^{2,α}` bound from bounds on the value, the first and second
  `fderivWithin` and the Hölder constant of the second one.
* `norm_chartCoefficientJet_le`: the development's chart coefficient jet norm is at most four
  times the reference `C^{1,α}` norm of the function it represents.
* `exists_chartCoefficientJet_of_holderNormWithin`: conversely, a function differentiable within
  the core with finite reference `C^{1,α}` norm is the value of a closed coefficient jet.
* `dist_metricCoefficient_le`: hence the distance in `surfaceMetricCoefficientSpace` is at most
  four times `atlasMetricHolderDist`.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology NNReal

set_option autoImplicit false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-! ## Upper bound for the `C^{2,α}` norm -/

private theorem enorm_le_of_norm_le {F : Type*} [NormedAddCommGroup F] {v : F} {B : ℝ≥0}
    (h : ‖v‖ ≤ B) : ‖v‖ₑ ≤ (B : ℝ≥0∞) :=
  eNorm_le_coe.mpr (by exact_mod_cast h)

/-- The second iterated derivative within a uniquely differentiable set is bounded, as are its
differences, by the iterated `fderivWithin`. -/
private theorem norm_iteratedFDerivWithin_two_sub_le {S : Set SurfacePlane}
    (hS : UniqueDiffOn ℝ S) (f : SurfacePlane → ℝ) {x y : SurfacePlane} (hx : x ∈ S)
    (hy : y ∈ S) :
    ‖iteratedFDerivWithin ℝ 2 f S x - iteratedFDerivWithin ℝ 2 f S y‖ ≤
      ‖fderivWithin ℝ (fderivWithin ℝ f S) S x - fderivWithin ℝ (fderivWithin ℝ f S) S y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [sub_apply, iteratedFDerivWithin_two_apply f hS hx,
    iteratedFDerivWithin_two_apply f hS hy, Fin.prod_univ_two, ← mul_assoc]
  rw [← sub_apply, ← sub_apply]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))

private theorem norm_iteratedFDerivWithin_two_le {S : Set SurfacePlane}
    (hS : UniqueDiffOn ℝ S) (f : SurfacePlane → ℝ) {x : SurfacePlane} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ 2 f S x‖ ≤ ‖fderivWithin ℝ (fderivWithin ℝ f S) S x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDerivWithin_two_apply f hS hx, Fin.prod_univ_two, ← mul_assoc]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))

set_option maxHeartbeats 1000000 in
/-- **`C^{2,α}` bound.** Bounds by `B` on the value, the first and the iterated second
`fderivWithin`, and the `α`-Hölder constant `B` of the latter, give the reference norm `≤ 4B`. -/
theorem holderNormWithin_two_le {S : Set SurfacePlane} (hS : UniqueDiffOn ℝ S)
    {f : SurfacePlane → ℝ} {α : ℝ≥0} {B : ℝ≥0}
    (h0 : ∀ x ∈ S, ‖f x‖ ≤ B) (h1 : ∀ x ∈ S, ‖fderivWithin ℝ f S x‖ ≤ B)
    (h2 : ∀ x ∈ S, ‖fderivWithin ℝ (fderivWithin ℝ f S) S x‖ ≤ B)
    (hH : HolderOnWith B α (fderivWithin ℝ (fderivWithin ℝ f S) S) S) :
    holderNormWithin 2 (α : ℝ) S f ≤ 4 * (B : ℝ≥0∞) := by
  unfold holderNormWithin
  have e0 : (⨆ x ∈ S, ‖iteratedFDerivWithin ℝ 0 f S x‖ₑ) ≤ (B : ℝ≥0∞) := by
    refine iSup₂_le fun x hx => enorm_le_of_norm_le ?_
    rw [norm_iteratedFDerivWithin_zero]
    exact h0 x hx
  have e1 : (⨆ x ∈ S, ‖iteratedFDerivWithin ℝ 1 f S x‖ₑ) ≤ (B : ℝ≥0∞) := by
    refine iSup₂_le fun x hx => enorm_le_of_norm_le ?_
    rw [norm_iteratedFDerivWithin_one f (hS x hx)]
    exact h1 x hx
  have e2 : (⨆ x ∈ S, ‖iteratedFDerivWithin ℝ 2 f S x‖ₑ) ≤ (B : ℝ≥0∞) := by
    refine iSup₂_le fun x hx => enorm_le_of_norm_le ?_
    exact (norm_iteratedFDerivWithin_two_le hS f hx).trans (h2 x hx)
  have e3 : (⨆ x ∈ S, ⨆ y ∈ S, ‖iteratedFDerivWithin ℝ 2 f S x -
      iteratedFDerivWithin ℝ 2 f S y‖ₑ / edist x y ^ (α : ℝ)) ≤ (B : ℝ≥0∞) := by
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.div_le_of_le_mul ?_
    calc ‖iteratedFDerivWithin ℝ 2 f S x - iteratedFDerivWithin ℝ 2 f S y‖ₑ
        ≤ ‖fderivWithin ℝ (fderivWithin ℝ f S) S x -
            fderivWithin ℝ (fderivWithin ℝ f S) S y‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_iteratedFDerivWithin_two_sub_le hS f hx hy)
      _ = edist (fderivWithin ℝ (fderivWithin ℝ f S) S x)
            (fderivWithin ℝ (fderivWithin ℝ f S) S y) := by rw [eDist_eq_eNorm_sub]
      _ ≤ (B : ℝ≥0∞) * edist x y ^ (α : ℝ) := hH x hx y hy
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  calc _ ≤ (B : ℝ≥0∞) + B + B + B := add_le_add (add_le_add (add_le_add e0 e1) e2) e3
    _ = 4 * (B : ℝ≥0∞) := by ring

/-! ## Lower bound: the development's coefficient jet norm -/

namespace DirichletHolder

private theorem le_holderNormWithin_one_value {S : Set SurfacePlane} {f : SurfacePlane → ℝ}
    {α : ℝ} {x : SurfacePlane} (hx : x ∈ S) : ‖f x‖ₑ ≤ holderNormWithin 1 α S f := by
  unfold holderNormWithin
  refine le_trans ?_ le_self_add
  have h : ‖f x‖ₑ ≤ ⨆ x ∈ S, ‖iteratedFDerivWithin ℝ 0 f S x‖ₑ := by
    refine le_trans ?_ (le_iSup₂ (f := fun x (_ : x ∈ S) => ‖iteratedFDerivWithin ℝ 0 f S x‖ₑ) x hx)
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDerivWithin_zero]
  exact h.trans (Finset.single_le_sum (f := fun j => ⨆ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.mpr (by norm_num : 0 < 1 + 1)))

private theorem le_holderNormWithin_one_deriv {S : Set SurfacePlane} {f : SurfacePlane → ℝ}
    {α : ℝ} {x : SurfacePlane} (hx : x ∈ S) (hu : UniqueDiffWithinAt ℝ S x) :
    ‖fderivWithin ℝ f S x‖ₑ ≤ holderNormWithin 1 α S f := by
  unfold holderNormWithin
  refine le_trans ?_ le_self_add
  have h : ‖fderivWithin ℝ f S x‖ₑ ≤ ⨆ x ∈ S, ‖iteratedFDerivWithin ℝ 1 f S x‖ₑ := by
    refine le_trans ?_ (le_iSup₂ (f := fun x (_ : x ∈ S) => ‖iteratedFDerivWithin ℝ 1 f S x‖ₑ) x hx)
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDerivWithin_one f hu]
  exact h.trans (Finset.single_le_sum (f := fun j => ⨆ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.mpr (by norm_num : 1 < 1 + 1)))

private theorem le_holderNormWithin_one_holder {S : Set SurfacePlane} {f : SurfacePlane → ℝ}
    {α : ℝ} {x y : SurfacePlane} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDerivWithin ℝ 1 f S x - iteratedFDerivWithin ℝ 1 f S y‖ₑ / edist x y ^ α ≤
      holderNormWithin 1 α S f := by
  unfold holderNormWithin
  refine le_trans ?_ le_add_self
  exact le_trans (le_iSup₂ (f := fun y (_ : y ∈ S) =>
      ‖iteratedFDerivWithin ℝ 1 f S x - iteratedFDerivWithin ℝ 1 f S y‖ₑ / edist x y ^ α) y hy)
    (le_iSup₂ (f := fun x (_ : x ∈ S) => ⨆ y ∈ S,
      ‖iteratedFDerivWithin ℝ 1 f S x - iteratedFDerivWithin ℝ 1 f S y‖ₑ / edist x y ^ α) x hx)

private theorem norm_fderivWithin_sub_le_iterated {S : Set SurfacePlane} (f : SurfacePlane → ℝ)
    {x y : SurfacePlane} (hx : UniqueDiffWithinAt ℝ S x) (hy : UniqueDiffWithinAt ℝ S y) :
    ‖fderivWithin ℝ f S x - fderivWithin ℝ f S y‖ ≤
      ‖iteratedFDerivWithin ℝ 1 f S x - iteratedFDerivWithin ℝ 1 f S y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h := (iteratedFDerivWithin ℝ 1 f S x - iteratedFDerivWithin ℝ 1 f S y).le_opNorm
    (fun _ => v)
  rw [sub_apply, iteratedFDerivWithin_one_apply hx,
    iteratedFDerivWithin_one_apply hy] at h
  simpa only [sub_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one] using h

/-- **Coefficient jet norm.** On a compact convex chart core with nonempty interior, the
development's closed coefficient jet norm of a jet representing `f` is at most four times the
reference `C^{1,α}` norm of `f`. -/
theorem norm_chartCoefficientJet_le {K : Set ChartPlane} (hKc : Convex ℝ (interior K))
    (hKcl : K = closure (interior K)) (hKi : (interior K).Nonempty)
    {α : ℝ≥0} (hα₁ : α ≤ 1) (J : chartCoefficientJets α K) {f : ChartPlane → ℝ}
    (hf : ∀ x (hx : x ∈ K), (J : ChartCoefficientFields α K).1 ⟨x, hx⟩ = f x)
    {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) (hN : holderNormWithin 1 (α : ℝ) K f ≤ δ) :
    ‖J‖ ≤ 4 * δ.toReal := by
  have hKconv : Convex ℝ K := hKcl ▸ hKc.closure
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hKconv hKi
  set M : ℝ := δ.toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  let f₀ := domainRead K (J : ChartCoefficientFields α K).1.toBoundedContinuousFunction
  let D₀ := domainRead K (J : ChartCoefficientFields α K).2.toBoundedContinuousFunction
  have hf₀ : EqOn f₀ f K := fun x hx => by
    change domainRead K _ x = f x
    rw [domainRead_of_mem _ _ hx]
    exact hf x hx
  have hDer : ∀ x ∈ K, HasFDerivWithinAt f (D₀ x) K x := by
    have hFC : ContinuousOn f₀ (closure (interior K)) := hKcl ▸ continuousOn_domainRead _ _
    have hDC : ContinuousOn D₀ (closure (interior K)) := hKcl ▸ continuousOn_domainRead _ _
    intro x hx
    have h := hasFDerivWithinAt_closure_of_convex hKc hFC hDC
      (fun y hy => J.property y hy) (by rw [← hKcl]; exact hx)
    rw [← hKcl] at h
    exact HasFDerivWithinAt.congr h (fun y hy => (hf₀ hy).symm) (hf₀ hx).symm
  have hfd : ∀ x ∈ K, fderivWithin ℝ f K x = D₀ x := fun x hx => (hDer x hx).fderivWithin (hKu x hx)
  -- pointwise bounds
  have hval : ∀ x ∈ K, ‖f x‖ ≤ M := fun x hx => by
    have h := (le_holderNormWithin_one_value (f := f) (α := (α : ℝ)) hx).trans hN
    have := ENNReal.toReal_mono hδ h
    rwa [toReal_eNorm] at this
  have hder : ∀ x ∈ K, ‖fderivWithin ℝ f K x‖ ≤ M := fun x hx => by
    have h := (le_holderNormWithin_one_deriv (f := f) (α := (α : ℝ)) hx (hKu x hx)).trans hN
    have := ENNReal.toReal_mono hδ h
    rwa [toReal_eNorm] at this
  have hδc : (δ.toNNReal : ℝ≥0∞) = δ := ENNReal.coe_toNNReal hδ
  have hhol : HolderOnWith δ.toNNReal α (fderivWithin ℝ f K) K := by
    intro x hx y hy
    rw [hδc]
    by_cases hxy : x = y
    · subst hxy
      simp
    have he0 : edist x y ≠ 0 := (edist_pos.mpr hxy).ne'
    have hpos : edist x y ^ (α : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr he0) (edist_ne_top x y)).ne'
    have htop : edist x y ^ (α : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg α.2 (edist_ne_top x y)
    have h := (le_holderNormWithin_one_holder (f := f) (α := (α : ℝ)) hx hy).trans hN
    rw [ENNReal.div_le_iff hpos htop] at h
    refine le_trans ?_ h
    rw [eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (norm_fderivWithin_sub_le_iterated f (hKu x hx) (hKu y hy))
  -- the value field
  have hdiff : DifferentiableOn ℝ f K := fun x hx => (hDer x hx).differentiableWithinAt
  have hLip : LipschitzOnWith δ.toNNReal f K := by
    refine hKconv.lipschitzOnWith_of_nnNorm_fderivWithin_le hdiff fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ENNReal.coe_toNNReal_eq_toReal]
    exact hder x hx
  have hfHol : HolderOnWith (δ.toNNReal + 2 * δ.toNNReal) α f K :=
    hLip.holderOnWith_of_norm_le (fun x hx => by
      rw [ENNReal.coe_toNNReal_eq_toReal]; exact hval x hx) hα₁
  have hv : ‖(J : ChartCoefficientFields α K).1‖ ≤ M + (δ.toNNReal + 2 * δ.toNNReal : ℝ≥0) := by
    refine HolderSpace.norm_le_of_norm_le_of_holderWith hM0 (fun x => ?_) ?_
    · rw [hf x x.2]; exact hval x x.2
    · intro x y
      rw [hf x x.2, hf y y.2]
      exact hfHol x x.2 y y.2
  have hw : ‖(J : ChartCoefficientFields α K).2‖ ≤ M + δ.toNNReal := by
    refine HolderSpace.norm_le_of_norm_le_of_holderWith hM0 (fun x => ?_) ?_
    · have h := hfd x x.2
      change fderivWithin ℝ f K x = domainRead K _ x at h
      rw [domainRead_of_mem _ _ x.2] at h
      change ‖(J : ChartCoefficientFields α K).2.toBoundedContinuousFunction x‖ ≤ M
      rw [← h]
      exact hder x x.2
    · intro x y
      have h₁ := hfd x x.2
      have h₂ := hfd y y.2
      change fderivWithin ℝ f K x = domainRead K _ x at h₁
      change fderivWithin ℝ f K y = domainRead K _ y at h₂
      rw [domainRead_of_mem _ _ x.2] at h₁
      rw [domainRead_of_mem _ _ y.2] at h₂
      change edist ((J : ChartCoefficientFields α K).2.toBoundedContinuousFunction x)
        ((J : ChartCoefficientFields α K).2.toBoundedContinuousFunction y) ≤ _
      rw [← h₁, ← h₂]
      exact hhol x x.2 y y.2
  change ‖(J : ChartCoefficientFields α K)‖ ≤ 4 * M
  rw [Prod.norm_def]
  push_cast at hv hw
  rw [← hMdef] at hv hw
  refine max_le (hv.trans (by linarith)) (hw.trans (by linarith))

set_option maxHeartbeats 1000000 in
/-- **Coefficient jet of a `C^{1,α}` function.** On a compact convex chart core with nonempty
interior, a function differentiable within the core whose reference `C^{1,α}` norm is finite is
the value field of a closed coefficient jet. -/
theorem exists_chartCoefficientJet_of_holderNormWithin {K : Set ChartPlane} (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKi : (interior K).Nonempty) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ChartPlane → ℝ} (hf : DifferentiableOn ℝ f K)
    (hN : holderNormWithin 1 (α : ℝ) K f ≠ ⊤) :
    ∃ J : chartCoefficientJets α K,
      ∀ x (hx : x ∈ K), (J : ChartCoefficientFields α K).1 ⟨x, hx⟩ = f x := by
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hKconv hKi
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  set δ := holderNormWithin 1 (α : ℝ) K f with hδdef
  set M : ℝ := δ.toReal with hMdef
  have hval : ∀ x ∈ K, ‖f x‖ ≤ M := fun x hx => by
    have h := (le_holderNormWithin_one_value (f := f) (α := (α : ℝ)) hx).trans le_rfl
    have := ENNReal.toReal_mono hN h
    rwa [toReal_eNorm] at this
  have hder : ∀ x ∈ K, ‖fderivWithin ℝ f K x‖ ≤ M := fun x hx => by
    have h := le_holderNormWithin_one_deriv (f := f) (α := (α : ℝ)) hx (hKu x hx)
    have := ENNReal.toReal_mono hN h
    rwa [toReal_eNorm] at this
  have hδc : (δ.toNNReal : ℝ≥0∞) = δ := ENNReal.coe_toNNReal hN
  have hhol : HolderOnWith δ.toNNReal α (fderivWithin ℝ f K) K := by
    intro x hx y hy
    rw [hδc]
    by_cases hxy : x = y
    · subst hxy
      simp
    have he0 : edist x y ≠ 0 := (edist_pos.mpr hxy).ne'
    have hpos : edist x y ^ (α : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr he0) (edist_ne_top x y)).ne'
    have htop : edist x y ^ (α : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg α.2 (edist_ne_top x y)
    have h := le_holderNormWithin_one_holder (f := f) (α := (α : ℝ)) hx hy
    rw [ENNReal.div_le_iff hpos htop] at h
    refine le_trans ?_ h
    rw [eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (norm_fderivWithin_sub_le_iterated f (hKu x hx) (hKu y hy))
  have hLip : LipschitzOnWith δ.toNNReal f K := by
    refine hKconv.lipschitzOnWith_of_nnNorm_fderivWithin_le hf fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ENNReal.coe_toNNReal_eq_toReal]
    exact hder x hx
  have hfHol : HolderOnWith (δ.toNNReal + 2 * δ.toNNReal) α f K :=
    hLip.holderOnWith_of_norm_le (fun x hx => by
      rw [ENNReal.coe_toNNReal_eq_toReal]; exact hval x hx) hα₁
  -- the two Hölder fields
  let v₀ : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => f x, hf.continuousOn.domRestrict⟩
  let D₀ : BoundedContinuousFunction K (ChartPlane →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => fderivWithin ℝ f K x, (hhol.continuousOn hα₀).domRestrict⟩
  have hv₀ : MemHolder α v₀ := ⟨_, fun x y => hfHol x x.2 y y.2⟩
  have hD₀ : MemHolder α D₀ := ⟨_, fun x y => hhol x x.2 y y.2⟩
  let a : ChartCoefficientFields α K :=
    (HolderSpace.ofBoundedContinuousFunction v₀ hv₀,
      HolderSpace.ofBoundedContinuousFunction D₀ hD₀)
  have ha : a ∈ chartCoefficientJets α K := by
    intro x hx
    have hxK : x ∈ K := interior_subset hx
    have hn : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    have h1 : HasFDerivAt f (fderivWithin ℝ f K x) x :=
      ((hf x hxK).hasFDerivWithinAt).hasFDerivAt hn
    have hr : domainRead K (⇑a.2.toBoundedContinuousFunction) x = fderivWithin ℝ f K x := by
      rw [domainRead_of_mem _ _ hxK]
      simp [a, D₀, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      rfl
    rw [hr]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    rw [domainRead_of_mem _ _ hy]
    simp [a, v₀, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    rfl
  refine ⟨⟨a, ha⟩, fun x hx => ?_⟩
  change (HolderSpace.ofBoundedContinuousFunction v₀ hv₀) ⟨x, hx⟩ = f x
  rw [← HolderSpace.toBoundedContinuousFunction_apply,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Metric coefficient distance.** For two coefficient fields of the development reading the
chart coefficient matrices `G₁, G₂` on the closed cores, their distance is at most four times
the reference `C^{1,α}` atlas distance. -/
theorem dist_metricCoefficient_le {M ι : Type} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {α : ℝ≥0} (hα₁ : α ≤ 1) (A B : surfaceMetricCoefficientSpace c α)
    (G₁ G₂ : ι → SurfacePlane → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x A.val = G₁ i x)
    (hB : ∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x B.val = G₂ i x)
    (hδ : atlasMetricHolderDist c 1 (α : ℝ) G₁ G₂ ≠ ⊤) :
    dist A B ≤ 4 * (atlasMetricHolderDist c 1 (α : ℝ) G₁ G₂).toReal := by
  set δ := atlasMetricHolderDist c 1 (α : ℝ) G₁ G₂ with hδdef
  have h4 : (0 : ℝ) ≤ 4 * δ.toReal := by positivity
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg h4).2 fun i => (pi_norm_le_iff_of_nonneg h4).2 fun a =>
    (pi_norm_le_iff_of_nonneg h4).2 fun b => ?_
  have hK := (c i).coordinateClosure_eq_closure_domain (hc i)
  have hKi := (c i).interior_coordinateClosure_eq_domain (hc i)
  refine norm_chartCoefficientJet_le (hKi ▸ (c i).convex_domain) (by rw [hKi]; exact hK)
    (hKi ▸ (c i).domain_nonempty) hα₁ _ (f := fun q => G₁ i q a b - G₂ i q a b) ?_ hδ ?_
  · intro x hx
    have h1 := congrArg (fun G : Mat₂ => G a b) (hA i ⟨x, hx⟩)
    have h2 := congrArg (fun G : Mat₂ => G a b) (hB i ⟨x, hx⟩)
    simp only [metricCoefficientAtL_apply, chartMetricCoefficientRead, Matrix.of_apply,
      chartCoefficientRead_of_mem _ hx] at h1 h2
    rw [← h1, ← h2]
    rfl
  · have hab : holderNormWithin 1 (α : ℝ) (c i).coordinateClosure
        (fun q => G₁ i q a b - G₂ i q a b) ≤
        ∑ a : Fin 2, ∑ b : Fin 2, holderNormWithin 1 (α : ℝ) (c i).coordinateClosure
          (fun q => G₁ i q a b - G₂ i q a b) :=
      (Finset.single_le_sum (f := fun b => holderNormWithin 1 (α : ℝ) (c i).coordinateClosure
          (fun q => G₁ i q a b - G₂ i q a b)) (fun _ _ => bot_le) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b : Fin 2, holderNormWithin 1 (α : ℝ)
          (c i).coordinateClosure (fun q => G₁ i q a b - G₂ i q a b))
          (fun _ _ => bot_le) (Finset.mem_univ a))
    exact hab.trans (le_iSup (fun i => ∑ a : Fin 2, ∑ b : Fin 2, holderNormWithin 1 (α : ℝ)
      (c i).coordinateClosure (fun q => G₁ i q a b - G₂ i q a b)) i)

end DirichletHolder

end PLaplaceGenus

#print axioms PLaplaceGenus.holderNormWithin_two_le
#print axioms PLaplaceGenus.DirichletHolder.norm_chartCoefficientJet_le
#print axioms PLaplaceGenus.DirichletHolder.dist_metricCoefficient_le
#print axioms PLaplaceGenus.DirichletHolder.exists_chartCoefficientJet_of_holderNormWithin
