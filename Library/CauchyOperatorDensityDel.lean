import CauchyOperatorDensity

/-!
# Global density of `∂` on `(0,1)`-forms (Lemma 3, paragraph "Density", `D = ∂`)

Let `Y` be a connected Riemann surface, `X ⊆ Y` compact with `Y \ X ≠ ∅`, and `F` a finite
holomorphic chart family covering `X`. For every `(1,1)`-form `g` whose coefficients are
continuous on the core slices over `X` and every `ε > 0` there is a smooth `(0,1)`-form `b`
with compact support in `Y` such that `‖∂ b - g‖_X < ε` (`HolChartFamily.exists_del_approx`).

The planar input is the `∂̄` annihilator theorem applied to the conjugate functional
`f ↦ conj (ℓ (conj f))` (`conjDual`), using `∂ (conj v) = conj (∂̄ v)`.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate BoundedContinuousFunction ENNReal

noncomputable section

namespace PLaplaceGenus

/-! ### Conjugation -/

/-- `∂ (conj v) = conj (∂̄ v)`. -/
theorem dz_conj_eq {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    dz (fun w => conj (v w)) z = conj (dzbar v z) := by
  have h : HasFDerivAt (fun w => conj (v w))
      (wirtingerPartsCLM (conj (dzbar v z)) (conj (dz v z))) z := by
    refine ((conjCLE.hasFDerivAt (x := v z)).comp z hv.hasFDerivAt).congr_fderiv ?_
    ext1 u
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      fderiv_eq_wirtingerPartsCLM_dz_dzbar, wirtingerPartsCLM_apply, smul_eq_mul]
    simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_add, map_mul, conj_conj]
    ring
  exact (dz_dzbar_of_fderiv_eq h.fderiv).1

/-- The complex conjugate of a bounded continuous function. -/
def conjBCF (f : ℂ →ᵇ ℂ) : ℂ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => conj (f z))
    (continuous_conj.comp f.continuous) ‖f‖ fun z => by
      rw [Complex.norm_conj]; exact f.norm_coe_le_norm z

@[simp]
theorem conjBCF_apply (f : ℂ →ᵇ ℂ) (z : ℂ) : conjBCF f z = conj (f z) :=
  rfl

theorem conjBCF_conjBCF (f : ℂ →ᵇ ℂ) : conjBCF (conjBCF f) = f := by
  ext z; simp

theorem norm_conjBCF_le (f : ℂ →ᵇ ℂ) : ‖conjBCF f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun z => by
    rw [conjBCF_apply, Complex.norm_conj]; exact f.norm_coe_le_norm z

theorem support_conjBCF (f : ℂ →ᵇ ℂ) : support (conjBCF f) = support f := by
  ext z; simp [mem_support]

theorem tsupport_conjBCF (f : ℂ →ᵇ ℂ) : tsupport (conjBCF f) = tsupport f := by
  rw [tsupport, support_conjBCF, tsupport]

theorem hasCompactSupport_conjBCF {f : ℂ →ᵇ ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (conjBCF f) := by
  rw [HasCompactSupport, tsupport_conjBCF]; exact hf

/-- The conjugate functional `f ↦ conj (L (conj f))`. -/
def conjDual (L : (ℂ →ᵇ ℂ) →L[ℂ] ℂ) : (ℂ →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => conj (L (conjBCF f))
      map_add' := fun f g => by
        rw [show conjBCF (f + g) = conjBCF f + conjBCF g by ext z; simp, map_add, map_add]
      map_smul' := fun c f => by
        rw [show conjBCF (c • f) = conj c • conjBCF f by ext z; simp, map_smul, smul_eq_mul,
          map_mul, conj_conj, RingHom.id_apply, smul_eq_mul] }
    ‖L‖ fun f => by
      show ‖conj (L (conjBCF f))‖ ≤ ‖L‖ * ‖f‖
      rw [Complex.norm_conj]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_conjBCF_le f) (norm_nonneg _))

theorem conjDual_apply (L : (ℂ →ᵇ ℂ) →L[ℂ] ℂ) (f : ℂ →ᵇ ℂ) :
    conjDual L f = conj (L (conjBCF f)) :=
  rfl

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### Smooth compactly supported `(0,1)`-forms and `∂` -/

/-- Smooth `(0,1)`-forms with compact support in `Y`: the coefficients vanish over the complement
of a compact set. -/
def compactForms : Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {b | b ∈ F.smoothFormSpace 0 1 ∧ ∃ K : Set Y, IsCompact K ∧
    ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∉ K → b j z = 0}
  add_mem' {b b'} hb hb' := by
    obtain ⟨K, hK, hbK⟩ := hb.2
    obtain ⟨K', hK', hbK'⟩ := hb'.2
    refine ⟨(F.smoothFormSpace 0 1).add_mem hb.1 hb'.1, K ∪ K', hK.union hK', fun j z hz hzK => ?_⟩
    simp only [Pi.add_apply, hbK j z hz (fun h => hzK (Or.inl h)),
      hbK' j z hz (fun h => hzK (Or.inr h)), add_zero]
  zero_mem' := ⟨(F.smoothFormSpace 0 1).zero_mem, ∅, isCompact_empty, fun _ _ _ _ => rfl⟩
  smul_mem' c b hb := by
    obtain ⟨K, hK, hbK⟩ := hb.2
    refine ⟨(F.smoothFormSpace 0 1).smul_mem c hb.1, K, hK, fun j z hz hzK => ?_⟩
    simp [hbK j z hz hzK]

theorem compactForms_le : F.compactForms ≤ F.smoothFormSpace 0 1 := fun _ hb => hb.1

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- `b ↦ (∂ b)|_X` on smooth compactly supported `(0,1)`-forms. -/
def delSlice (X : Set Y) : F.compactForms →ₗ[ℂ] F.DensitySliceSpace X :=
  (F.toSliceL X 1 1).comp (F.del.comp (Submodule.inclusion F.compactForms_le))

theorem delSlice_apply (X : Set Y) (b : F.compactForms) (i : ι) (z : F.coreSlice X i) :
    F.delSlice X b i z =
      ((F.del ⟨b, F.compactForms_le b.2⟩ : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) i z :=
  rfl

/-- Pushforwards of smooth coordinate functions with compact support in a chart target are
smooth compactly supported `(0,1)`-forms. -/
theorem push_mem_compactForms [T2Space Y] {i : ι} {w : ℂ → ℂ} (hws : ContDiff ℝ ∞ w)
    (hw : HasCompactSupport w) (hwi : tsupport w ⊆ (F.chart i).target) :
    F.push 0 1 i w ∈ F.compactForms := by
  refine ⟨F.push_mem_smoothFormSpace 0 1 hw hwi hws.contDiffOn,
    (F.chart i).symm '' tsupport w, F.isCompact_symm_image hw hwi, fun j z _ hzK => ?_⟩
  by_cases hzi : z ∈ F.overlap j i
  · have h' : w (F.transition j i z) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hzK ⟨_, h, F.symm_transition hzi⟩
    rw [F.push_of_mem 0 1 _ hzi, h', zero_mul, zero_mul]
  · exact F.push_of_notMem 0 1 _ hzi

variable {F}

namespace Cutoffs

variable (C : F.Cutoffs) [T2Space Y] [Fintype ι]

theorem dz_eq_zero_of_notMem {w : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport w) : dz w z = 0 := by
  rw [dz_congr (notMem_tsupport_iff_eventuallyEq.1 hz)]
  simp [dz]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [Fintype ι] in
theorem mul_dz_eq {i : ι} {w : ℂ → ℂ} (hwU : tsupport w ⊆ C.U i) :
    (fun z => C.χ i z * dz w z) = dz w := by
  funext z
  by_cases hz : z ∈ C.U i
  · rw [C.χ_eq_one i hz, Pi.one_apply, one_mul]
  · rw [dz_eq_zero_of_notMem (fun h => hz (hwU h)), mul_zero]

/-- `pushL i (∂ w)` is the restriction of `∂` of the pushforward of `w`. -/
theorem pushL_del (X : Set Y) {i : ι} {w : ℂ → ℂ} (hws : ContDiff ℝ ∞ w)
    (hw : HasCompactSupport w) (hwU : tsupport w ⊆ C.U i) (g : ℂ →ᵇ ℂ)
    (hg : ∀ z, g z = dz w z) :
    C.pushL X 1 1 i g = F.delSlice X ⟨F.push 0 1 i w,
      F.push_mem_compactForms hws hw (hwU.trans (C.U_subset_target i))⟩ := by
  have hwi := hwU.trans (C.U_subset_target i)
  have hgw : (g : ℂ → ℂ) = dz w := funext hg
  funext j
  ext z
  have hzt : (z : ℂ) ∈ (F.chart j).target := F.core_subset_target j z.2.1
  rw [pushL_apply, delSlice_apply, hgw, C.mul_dz_eq hwU, F.del_apply_of_mem _ hzt]
  show F.push 1 1 i (dz w) j z = dz (F.push 0 1 i w j) z
  rw [F.dz_push hw hwi hzt fun _ => (hws.differentiable (by simp)).differentiableAt]

/-- **Localization for `∂`.** An annihilator of `∂` is, in chart `i`, the conjugate of
integration against a holomorphic density on `U i`. -/
theorem exists_density_del (X : Set Y) (ℓ : StrongDual ℂ (F.DensitySliceSpace X))
    (hℓ : ∀ b, ℓ (F.delSlice X b) = 0) (i : ι) :
    ∃ a : ℂ → ℂ, DifferentiableOn ℂ a (C.U i) ∧
      ∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ C.U i →
        conjDual (ℓ.comp (C.pushL X 1 1 i)) f = ∫ z, a z * f z :=
  exists_differentiableOn_density_of_annihilates_dbar _ (C.isOpen_U i)
    fun v hvs hv hvU g hg => by
      have hcs : ContDiff ℝ ∞ (fun z => conj (v z)) := conjCLE.contDiff.comp hvs
      have hcc : HasCompactSupport (fun z => conj (v z)) := hv.comp_left (map_zero _)
      have hcU : tsupport (fun z => conj (v z)) ⊆ C.U i :=
        (tsupport_comp_subset (map_zero (starRingEnd ℂ)) v).trans hvU
      rw [conjDual_apply, ContinuousLinearMap.comp_apply,
        C.pushL_del X hcs hcc hcU (conjBCF g) fun z => by
          rw [conjBCF_apply, hg z, dz_conj_eq (hvs.differentiable (by simp)).differentiableAt]
          rfl, hℓ, map_zero]

/-- **The `∂` case.** An annihilator of `(∂ b)|_X` kills `pushL₁₁ i f` for every continuous `f`
with compact support in `U i`. -/
theorem pushL_eq_zero_of_del_annihilates [ConnectedSpace Y] {X : Set Y}
    (ℓ : StrongDual ℂ (F.DensitySliceSpace X)) (hℓ : ∀ b, ℓ (F.delSlice X b) = 0) (hX : IsClosed X)
    (hXc : (Xᶜ).Nonempty) (hF : F.covers X) {i : ι} (f : ℂ →ᵇ ℂ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ C.U i) : ℓ (C.pushL X 1 1 i f) = 0 := by
  choose a ha hrep using C.exists_density_del X ℓ hℓ
  have hconj : ∀ i (f : ℂ →ᵇ ℂ), ℓ (C.pushL X 1 1 i f) =
      conj (conjDual (ℓ.comp (C.pushL X 1 1 i)) (conjBCF f)) := fun i f => by
    rw [conjDual_apply, conj_conj, conjBCF_conjBCF, ContinuousLinearMap.comp_apply]
  refine C.pushL_eq_zero_of_annihilates 1 1 ℓ a ha
    (fun i W hW hWU h0 => eqOn_zero_of_integral_vanish
      (fun f => conjDual (ℓ.comp (C.pushL X 1 1 i)) f) (ha i).continuousOn (hrep i) hW hWU
      fun f hfc hfW => ?_)
    (fun i W hWU haW f hfc hfW => ?_) hX hXc hF f hfc hfU
  · rw [conjDual_apply, ContinuousLinearMap.comp_apply,
      h0 _ (hasCompactSupport_conjBCF hfc) (by rw [tsupport_conjBCF]; exact hfW), map_zero]
  · have hts : tsupport (conjBCF f) ⊆ W := by rw [tsupport_conjBCF]; exact hfW
    rw [hconj, hrep i _ (hasCompactSupport_conjBCF hfc) (hts.trans hWU),
      integral_mul_eq_zero haW hts, map_zero]

end Cutoffs

/-- **Global density of `∂`.** Let `Y` be a connected Riemann surface, `X ⊆ Y` compact with
`Y \ X` nonempty, and `F` a finite holomorphic chart family covering `X`. Every `(1,1)`-form `g`
with coefficients continuous on the core slices over `X` is a uniform limit on `X` of `∂ b`,
`b` a smooth `(0,1)`-form with compact support in `Y`. -/
theorem exists_del_approx [T2Space Y] [SigmaCompactSpace Y]
    [ConnectedSpace Y] [Fintype ι] (F : HolChartFamily Y ι) {X : Set Y} (hX : IsCompact X)
    (hXc : (Xᶜ).Nonempty) (hF : F.covers X) {g : ι → ℂ → ℂ} (hg : g ∈ F.formSpace 1 1)
    (hgc : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : ι → ℂ → ℂ) (hb : b ∈ F.compactForms),
      F.supNormOn X (((F.del ⟨b, F.compactForms_le hb⟩ : F.smoothFormSpace 1 1) :
        ι → ℂ → ℂ) - g) < ENNReal.ofReal ε := by
  obtain ⟨φ, hφc, hφs, hφt, hφg⟩ := exists_decomposition (p := 1) (q := 1) hX hF hg hgc
  obtain ⟨C⟩ := F.nonempty_cutoffs
  have hφU : ∀ i, tsupport (φ i) ⊆ C.U i := fun i =>
    (hφt i).trans (interior_subset.trans (C.core_subset_U i))
  set x : F.DensitySliceSpace X := ∑ i, C.pushL X 1 1 i (annBCF (φ i) (hφc i) (hφs i)) with hxdef
  have hxg : ∀ j (z : F.coreSlice X j), x j z = g j z := by
    intro j z
    rw [hxdef, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply, ← hφg j z z.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact C.pushL_apply_of_tsupport X 1 1 (hφU i) j z
  set M : Submodule ℂ (F.DensitySliceSpace X) := LinearMap.range (F.delSlice X) with hMdef
  have hxM : x ∈ closure (M : Set (F.DensitySliceSpace X)) := by
    by_contra hx
    have hn : ‖(Submodule.Quotient.mk x : F.DensitySliceSpace X ⧸ M)‖ ≠ 0 := fun h =>
      hx ((QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure (S := M.toAddSubgroup) (m := x)).1 h)
    obtain ⟨ψ, -, hψx⟩ := exists_dual_vector ℂ _ hn
    set ℓ : StrongDual ℂ (F.DensitySliceSpace X) :=
      (ψ.toLinearMap.comp M.mkQ).mkContinuous ‖ψ‖ fun e => by
        show ‖ψ (Submodule.Quotient.mk e)‖ ≤ ‖ψ‖ * ‖e‖
        exact (ψ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le _ e) (norm_nonneg _))
      with hℓdef
    have hℓ : ∀ b, ℓ (F.delSlice X b) = 0 := fun b => by
      show ψ (Submodule.Quotient.mk (F.delSlice X b)) = 0
      rw [(Submodule.Quotient.mk_eq_zero M).2 ⟨b, rfl⟩, map_zero]
    have hℓx : ℓ x ≠ 0 := by
      show ψ (Submodule.Quotient.mk x) ≠ 0
      rw [hψx]
      exact ofReal_ne_zero.2 hn
    apply hℓx
    rw [hxdef, map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      C.pushL_eq_zero_of_del_annihilates ℓ hℓ hX.isClosed hXc hF _ (hφs i) (hφU i)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hxM ε hε
  refine ⟨b, b.2, lt_of_le_of_lt (supNormOn_le_ofReal fun j z hz => ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 hb)⟩
  rw [dist_comm, dist_eq_norm, Pi.sub_apply]
  have h := norm_apply_le_norm F (F.delSlice X b - x) j ⟨z, hz⟩
  rwa [Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply, hxg] at h

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.dz_conj_eq
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.exists_density_del
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.pushL_eq_zero_of_del_annihilates
#print axioms PLaplaceGenus.HolChartFamily.exists_del_approx
