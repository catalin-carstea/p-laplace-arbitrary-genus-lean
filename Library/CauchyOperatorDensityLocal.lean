import CauchyOperatorDensityPieces
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Global density of `∂̄`: localization and vanishing of an annihilator

Let `ℓ` be a bounded functional on the slice space `DensitySliceSpace F X` annihilating `(∂̄ v)|_X` for
every smooth compactly supported `v` on `Y`.

* `Cutoffs.pushL_dbar` : `pushL i (∂̄ w) = (∂̄ (chartExt i w))|_X` for smooth `w` with compact
  support in `U i`.
* `Cutoffs.exists_density` (**localization**) : `ℓ ∘ pushL i` is integration against a function
  `a i` holomorphic on `U i`, on continuous tests with compact support in `U i`.
* `Cutoffs.eventuallyEq_zero_of_notMem` : `a i` vanishes near the coordinates of points off `X`.
* `Cutoffs.eventuallyEq_zero_of_eventuallyEq_zero` (**compatibility**) : vanishing of `a k` near
  the `k`-coordinate of a point implies vanishing of `a i` near its `i`-coordinate.
* `Cutoffs.eqOn_zero_density` (**vanishing**) : on connected `Y` with `X` closed, `Y \ X ≠ ∅`
  and `X` covered by the cores, every `a i` vanishes on `U i`; hence `ℓ (pushL i f) = 0` for every
  continuous `f` with compact support in `U i` (`Cutoffs.pushL_eq_zero_of_annihilates`).
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

/-- A continuous density representing a functional that vanishes on tests supported in an open
`W` vanishes on `W`. -/
theorem eqOn_zero_of_integral_vanish (L : (ℂ →ᵇ ℂ) → ℂ) {a : ℂ → ℂ} {V W : Set ℂ}
    (ha : ContinuousOn a V)
    (hrep : ∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ V → L f = ∫ z, a z * f z)
    (hW : IsOpen W) (hWV : W ⊆ V)
    (h0 : ∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ W → L f = 0) :
    EqOn a 0 W := by
  refine eqOn_of_integral_mul_eq hW (ha.mono hWV) continuousOn_const fun f hfc hfW => ?_
  rw [← hrep f hfc (hfW.trans hWV), h0 f hfc hfW]
  simp

/-- A density vanishing on `V` represents the zero functional on tests supported in `V`. -/
theorem integral_mul_eq_zero {a f : ℂ → ℂ} {V : Set ℂ} (ha : EqOn a 0 V) (hf : tsupport f ⊆ V) :
    ∫ z, a z * f z = 0 := by
  have : (fun z => a z * f z) = fun _ => 0 := by
    funext z
    by_cases hz : z ∈ V
    · rw [ha hz, Pi.zero_apply, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hf h)), mul_zero]
  rw [this, integral_zero]

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

namespace Cutoffs

variable (C : F.Cutoffs) [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [Fintype ι]

theorem dzbar_eq_zero_of_notMem {w : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport w) : dzbar w z = 0 := by
  rw [dzbar_congr (notMem_tsupport_iff_eventuallyEq.1 hz)]
  simp [dzbar]

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [Fintype ι] in
theorem mul_dzbar_eq {i : ι} {w : ℂ → ℂ} (hwU : tsupport w ⊆ C.U i) :
    (fun z => C.χ i z * dzbar w z) = dzbar w := by
  funext z
  by_cases hz : z ∈ C.U i
  · rw [C.χ_eq_one i hz, Pi.one_apply, one_mul]
  · rw [dzbar_eq_zero_of_notMem (fun h => hz (hwU h)), mul_zero]

/-- `pushL i (∂̄ w)` is the restriction of `∂̄` of the extension of `w` by zero. -/
theorem pushL_dbar (X : Set Y) {i : ι} {w : ℂ → ℂ} (hws : ContDiff ℝ ∞ w)
    (hw : HasCompactSupport w) (hwU : tsupport w ⊆ C.U i) (g : ℂ →ᵇ ℂ)
    (hg : ∀ z, g z = conjWirtingerDeriv w z 1) :
    C.pushL X 0 1 i g = F.dbarSlice X ⟨F.chartExt i w, mem_smoothCompact.2
      ⟨F.contMDiff_chartExt hws hw (hwU.trans (C.U_subset_target i)),
        F.hasCompactSupport_chartExt hw (hwU.trans (C.U_subset_target i))⟩⟩ := by
  have hwi := hwU.trans (C.U_subset_target i)
  have hgw : (g : ℂ → ℂ) = dzbar w := funext hg
  funext j
  ext z
  have hzt : (z : ℂ) ∈ (F.chart j).target := F.core_subset_target j z.2.1
  rw [pushL_apply, dbarSlice_apply, hgw, C.mul_dzbar_eq hwU, F.dbar_apply_of_mem _ hzt]
  have hev : F.ofFun (F.chartExt i w) j =ᶠ[𝓝 (z : ℂ)] F.push 0 0 i w j :=
    Filter.eventually_of_mem ((F.chart j).open_target.mem_nhds hzt) fun u hu =>
      F.ofFun_chartExt w hu
  show F.push 0 1 i (dzbar w) j z = dzbar (F.ofFun (F.chartExt i w) j) z
  rw [dzbar_congr hev, F.dzbar_push hw hwi hzt fun _ =>
    (hws.differentiable (by simp)).differentiableAt]

/-- **Localization.** An annihilator of `∂̄` is, in chart `i`, integration against a
holomorphic density on `U i`. -/
theorem exists_density (X : Set Y) (ℓ : StrongDual ℂ (F.DensitySliceSpace X))
    (hℓ : ∀ v, ℓ (F.dbarSlice X v) = 0) (i : ι) :
    ∃ a : ℂ → ℂ, DifferentiableOn ℂ a (C.U i) ∧
      ∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ C.U i →
        ℓ (C.pushL X 0 1 i f) = ∫ z, a z * f z :=
  exists_differentiableOn_density_of_annihilates_dbar (ℓ.comp (C.pushL X 0 1 i)) (C.isOpen_U i)
    fun w hws hw hwU g hg => by
      rw [ContinuousLinearMap.comp_apply, C.pushL_dbar X hws hw hwU g hg]
      exact hℓ _

section Vanishing

/-! The vanishing argument only uses two properties of the local densities `a i`, valid for
`∂̄` (densities `a`) and for `∂` (densities `conj a`): `hvan`, a functional vanishing on tests
supported in an open `W` has density vanishing on `W`; `hkill`, a density vanishing on `W` kills
tests supported in `W`. -/

variable (p q : ℕ) {X : Set Y} (ℓ : StrongDual ℂ (F.DensitySliceSpace X)) (a : ι → ℂ → ℂ)
  (ha : ∀ i, DifferentiableOn ℂ (a i) (C.U i))
  (hvan : ∀ i (W : Set ℂ), IsOpen W → W ⊆ C.U i →
    (∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ W → ℓ (C.pushL X p q i f) = 0) →
      EqOn (a i) 0 W)
  (hkill : ∀ i (W : Set ℂ), W ⊆ C.U i → EqOn (a i) 0 W →
    ∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ W → ℓ (C.pushL X p q i f) = 0)

include ha hvan hkill

omit ha hkill in
/-- **Vanishing off `X`.** -/
theorem eventuallyEq_zero_of_notMem (hX : IsClosed X) {i : ι} {y : Y} (hyX : y ∉ X)
    (hyi : y ∈ (F.chart i).source) (hUi : F.chart i y ∈ C.U i) :
    a i =ᶠ[𝓝 (F.chart i y)] 0 := by
  set W := C.U i ∩ ((F.chart i).target ∩ (F.chart i).symm ⁻¹' Xᶜ) with hWdef
  have hW : IsOpen W :=
    (C.isOpen_U i).inter ((F.chart i).isOpen_inter_preimage_symm hX.isOpen_compl)
  have hyW : F.chart i y ∈ W := ⟨hUi, (F.chart i).map_source hyi, by
    simp only [mem_preimage, (F.chart i).left_inv hyi]; exact hyX⟩
  have h0 : EqOn (a i) 0 W := by
    refine hvan i W hW inter_subset_left fun f _ hfW => ?_
    rw [C.pushL_eq_zero X p q (hfW.trans inter_subset_left) fun j z hz => ?_, map_zero]
    by_cases hzi : z ∈ F.overlap j i
    · have h' : f (F.transition j i z) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        have h2 := (hfW h).2.2
        simp only [mem_preimage, mem_compl_iff, F.symm_transition hzi] at h2
        exact h2 hz.2
      rw [F.push_of_mem p q _ hzi, h', zero_mul, zero_mul]
    · rw [F.push_of_notMem p q _ hzi]
  filter_upwards [hW.mem_nhds hyW] with u hu using h0 hu

omit ha in
/-- **Compatibility of the local densities.** -/
theorem eventuallyEq_zero_of_eventuallyEq_zero {i k : ι} {y : Y} (hyi : y ∈ (F.chart i).source)
    (hyk : y ∈ (F.chart k).source) (hUi : F.chart i y ∈ C.U i) (hUk : F.chart k y ∈ C.U k)
    (hk : a k =ᶠ[𝓝 (F.chart k y)] 0) : a i =ᶠ[𝓝 (F.chart i y)] 0 := by
  obtain ⟨W, hWa, hW, hyW⟩ := eventually_nhds_iff.1 hk
  set W' := C.U i ∩ (F.overlap i k ∩ F.transition i k ⁻¹' (W ∩ C.U k)) with hW'def
  have hW' : IsOpen W' := (C.isOpen_U i).inter
    ((F.differentiableOn_transition i k).continuousOn.isOpen_inter_preimage
      (F.isOpen_overlap i k) (hW.inter (C.isOpen_U k)))
  have hyW' : F.chart i y ∈ W' := by
    refine ⟨hUi, ⟨(F.chart i).map_source hyi, ?_⟩, ?_⟩
    · simp only [mem_preimage, (F.chart i).left_inv hyi]; exact hyk
    · show F.chart k ((F.chart i).symm (F.chart i y)) ∈ W ∩ C.U k
      rw [(F.chart i).left_inv hyi]
      exact ⟨hyW, hUk⟩
  have h0 : EqOn (a i) 0 W' := by
    refine hvan i W' hW' inter_subset_left fun f hfc hfW => ?_
    have hfi : tsupport f ⊆ (F.chart i).target :=
      fun x hx => (hfW hx).2.1.1
    have hfov : ∀ x, x ∉ F.overlap i k → f x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hfW h).2.1
    set K : Set ℂ := F.chart k '' ((F.chart i).symm '' tsupport f) with hKdef
    have hsk : (F.chart i).symm '' tsupport f ⊆ (F.chart k).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hfW hx).2.1.2
    have hK : IsCompact K :=
      (F.isCompact_symm_image hfc hfi).image_of_continuousOn ((F.chart k).continuousOn.mono hsk)
    have hKW : K ⊆ W ∩ C.U k := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hfW hx).2.2
    set f' : ℂ → ℂ := F.push p q i f k with hf'def
    have hf'K : ∀ z, z ∉ K → f' z = 0 := by
      intro z hz
      by_cases hzi : z ∈ F.overlap k i
      · have h' : f (F.transition k i z) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          apply hz
          refine ⟨(F.chart i).symm (F.transition k i z), ⟨_, h, rfl⟩, ?_⟩
          exact F.transition_transition_self hzi
        rw [hf'def, F.push_of_mem p q _ hzi, h', zero_mul, zero_mul]
      · rw [hf'def, F.push_of_notMem p q _ hzi]
    have hf'ts : tsupport f' ⊆ K :=
      closure_minimal (fun z hz => by by_contra h; exact hz (hf'K z h)) hK.isClosed
    have hKt : K ⊆ (F.chart k).target :=
      hKW.trans (inter_subset_right.trans (C.U_subset_target k))
    have hf'c : Continuous f' :=
      ((F.contDiffOn_push p q hfc hfi (n := 0) (contDiffOn_zero.2 f.continuous.continuousOn)
        k).continuousOn).continuous_of_tsupport_subset (F.chart k).open_target
        (hf'ts.trans hKt)
    have hf'cs : HasCompactSupport f' :=
      IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hf'ts
    set F' := annBCF f' hf'c hf'cs with hF'def
    have hF'U : tsupport F' ⊆ C.U k := hf'ts.trans (hKW.trans inter_subset_right)
    have hpush : C.pushL X p q i f = C.pushL X p q k F' := by
      funext j
      ext z
      rw [C.pushL_apply_of_tsupport X p q (hfW.trans inter_subset_left),
        C.pushL_apply_of_tsupport X p q hF'U]
      exact (F.push_push p q hfov j z).symm
    rw [hpush]
    exact hkill k (W ∩ C.U k) inter_subset_right (fun z hz => hWa z hz.1) F' hf'cs
      (hf'ts.trans hKW)
  filter_upwards [hW'.mem_nhds hyW'] with u hu using h0 hu

/-- **Vanishing of the local densities** on connected `Y`. -/
theorem eqOn_zero_density [ConnectedSpace Y] (hX : IsClosed X) (hXc : (Xᶜ).Nonempty)
    (hF : F.covers X) (i : ι) : EqOn (a i) 0 (C.U i) := by
  set Z : Set Y := {y | ∀ i, y ∈ (F.chart i).source → F.chart i y ∈ C.U i →
    a i =ᶠ[𝓝 (F.chart i y)] 0} with hZdef
  have hXZ : Xᶜ ⊆ Z := fun y hy i hyi hUi =>
    C.eventuallyEq_zero_of_notMem p q ℓ a hvan hX hy hyi hUi
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    by_cases hyX : y ∈ X
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hF hyX)
      have hyk : y ∈ (F.chart k).source := F.coreSet_subset_source k hk
      obtain ⟨z₀, hz₀, hyz⟩ := hk
      have hcy : F.chart k y = z₀ := by
        rw [← hyz]; exact (F.chart k).right_inv (F.core_subset_target k (interior_subset hz₀))
      have hUk : F.chart k y ∈ C.U k := by
        rw [hcy]; exact C.core_subset_U k (interior_subset hz₀)
      obtain ⟨W, hWa, hW, hyW⟩ := eventually_nhds_iff.1 (hy k hyk hUk)
      have hN : IsOpen ((F.chart k).source ∩ F.chart k ⁻¹' (W ∩ C.U k)) :=
        (F.chart k).continuousOn.isOpen_inter_preimage (F.chart k).open_source
          (hW.inter (C.isOpen_U k))
      refine Filter.mem_of_superset (hN.mem_nhds ⟨hyk, hyW, hUk⟩) fun y' hy' i hy'i hU'i => ?_
      refine C.eventuallyEq_zero_of_eventuallyEq_zero p q ℓ a hvan hkill hy'i hy'.1 hU'i hy'.2.2 ?_
      filter_upwards [hW.mem_nhds hy'.2.1] with u hu using hWa u hu
    · exact Filter.mem_of_superset (hX.isOpen_compl.mem_nhds hyX) hXZ
  have hZc : IsClosed Z := by
    refine isClosed_of_closure_subset fun y hy i hyi hUi => ?_
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (C.isOpen_U i) _ hUi
    have hN : IsOpen ((F.chart i).source ∩ F.chart i ⁻¹' Metric.ball (F.chart i y) r) :=
      (F.chart i).continuousOn.isOpen_inter_preimage (F.chart i).open_source Metric.isOpen_ball
    obtain ⟨y', hy'N, hy'Z⟩ :=
      mem_closure_iff.1 hy _ hN ⟨hyi, by
        simp only [mem_preimage]; exact Metric.mem_ball_self hr⟩
    have h1 := hy'Z i hy'N.1 (hrU hy'N.2)
    have han : AnalyticOnNhd ℂ (a i) (Metric.ball (F.chart i y) r) :=
      ((ha i).mono hrU).analyticOnNhd Metric.isOpen_ball
    have h2 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hy'N.2 h1
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with u hu using h2 hu
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ (hXc.mono hXZ)
  intro z hz
  have hzt := C.U_subset_target i hz
  have hy : (F.chart i).symm z ∈ Z := hZ ▸ mem_univ _
  have h := hy i ((F.chart i).map_target hzt) (by rw [(F.chart i).right_inv hzt]; exact hz)
  rw [(F.chart i).right_inv hzt] at h
  exact h.self_of_nhds

/-- **The annihilator kills every chart-localized family.** -/
theorem pushL_eq_zero_of_annihilates [ConnectedSpace Y] (hX : IsClosed X)
    (hXc : (Xᶜ).Nonempty) (hF : F.covers X) {i : ι} (f : ℂ →ᵇ ℂ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ C.U i) : ℓ (C.pushL X p q i f) = 0 :=
  hkill i (C.U i) subset_rfl (C.eqOn_zero_density p q ℓ a ha hvan hkill hX hXc hF i) f hfc hfU

end Vanishing

/-- **The `∂̄` case.** An annihilator of `(∂̄ v)|_X` kills `pushL i f` for every continuous `f`
with compact support in `U i`. -/
theorem pushL_eq_zero_of_dbar_annihilates [ConnectedSpace Y] {X : Set Y}
    (ℓ : StrongDual ℂ (F.DensitySliceSpace X)) (hℓ : ∀ v, ℓ (F.dbarSlice X v) = 0) (hX : IsClosed X)
    (hXc : (Xᶜ).Nonempty) (hF : F.covers X) {i : ι} (f : ℂ →ᵇ ℂ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ C.U i) : ℓ (C.pushL X 0 1 i f) = 0 := by
  choose a ha hrep using C.exists_density X ℓ hℓ
  refine C.pushL_eq_zero_of_annihilates 0 1 ℓ a ha
    (fun i W hW hWU h0 => eqOn_zero_of_integral_vanish (fun f => ℓ (C.pushL X 0 1 i f))
      (ha i).continuousOn (hrep i) hW hWU h0)
    (fun i W hWU haW f hfc hfW => ?_) hX hXc hF f hfc hfU
  rw [hrep i f hfc (hfW.trans hWU)]
  exact integral_mul_eq_zero haW hfW

end Cutoffs

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.pushL_dbar
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.exists_density
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.eventuallyEq_zero_of_notMem
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.eventuallyEq_zero_of_eventuallyEq_zero
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.eqOn_zero_density
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.pushL_eq_zero_of_dbar_annihilates
