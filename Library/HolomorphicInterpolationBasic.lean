import CauchyOperatorRightInverse
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Holomorphic interpolation (Lemma "Finite interpolation"), basic tools

* `dzbar_cexp_comp` : `∂̄ (exp ∘ g) = exp g · ∂̄ g`.
* `differentiableAt_complex_of_dzbar_eq_zero` : the bridge, a real differentiable function with
  `∂̄ f = 0` at a point is complex differentiable there.
* `HolChartFamily.exists_dbar_rightInverse_differentiable` : Lemma 3 (`∂̄` case) with the real
  differentiability of the outputs over `interior X` exposed.
* `HolChartFamily.HolAt`, `HolChartFamily.SimpleZero` : holomorphy of a function `Y → ℂ` at a
  point and simple zeros, read in every chart of the family containing the point; both can be
  checked in a single chart (`holAt_of_chart`, `simpleZero_of_chart`).
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- `∂̄ (exp ∘ g) = exp g · ∂̄ g`. -/
theorem dzbar_cexp_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    dzbar (fun w => Complex.exp (g w)) z = Complex.exp (g z) * dzbar g z := by
  have h := hg.hasFDerivAt.cexp
  have hf : fderiv ℝ (fun w => Complex.exp (g w)) z =
      wirtingerPartsCLM (Complex.exp (g z) * dz g z) (Complex.exp (g z) * dzbar g z) := by
    rw [h.fderiv]
    ext1 v
    have := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (fderiv_eq_wirtingerPartsCLM_dz_dzbar g z)
    simp only [smul_apply, smul_eq_mul] at this ⊢
    rw [this]
    simp only [wirtingerPartsCLM_apply, smul_eq_mul]
    ring
  exact (dz_dzbar_of_fderiv_eq hf).2

/-- **Bridge**: a real differentiable function with vanishing `∂̄` at a point is complex
differentiable there. -/
theorem differentiableAt_complex_of_dzbar_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (h : dzbar f z = 0) : DifferentiableAt ℂ f z :=
  (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hf).2 h

/-- A complex differentiable function has vanishing `∂̄`. -/
theorem dzbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dzbar f z = 0 := by
  simp [dzbar, hf.conjWirtingerDeriv_eq_zero]

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### The right inverse with differentiable outputs -/

section RightInverse

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y]
  [Fintype ι] {X : Set Y}

/-- **Lemma 3, `∂̄` case, with differentiable outputs.** On a connected Riemann surface, for a
compact `X` with nonempty complement covered by `F`, there is an operator `S` with outputs
functions (`(0,0)`-forms) such that for every `(0,1)`-form `f` continuous on the core slices and
`C^1` over `interior X`, `S f` is real differentiable with `∂̄ (S f) = f` at every point over
`interior X`. -/
theorem exists_dbar_rightInverse_differentiable (hX : IsCompact X) (hXc : (Xᶜ).Nonempty)
    (hF : F.covers X) :
    ∃ S : (ι → ℂ → ℂ) → (ι → ℂ → ℂ), (∀ f, S f ∈ F.formSpace 0 0) ∧
      ∀ f ∈ F.formSpace 0 1, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) →
        (∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) →
          ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
            DifferentiableAt ℝ (S f j) z ∧ dzbar (S f j) z = f j z := by
  obtain ⟨D⟩ := F.exists_parametrixData hX hF
  obtain ⟨R⟩ := D.exists_finiteRankCorrection hX (F.dbarDenseOn hX hXc hF)
  refine ⟨R.S hX, R.S_mem hX, fun f hf hcont hsmooth j z hz hzX => ⟨?_,
    R.dzbar_S_apply hX hf hcont hsmooth hz hzX⟩⟩
  have hgc := R.continuousOn_G hX hcont
  have hgs := R.contDiffOn_G hX hsmooth
  exact (D.differentiableAt_P hX hgc hgs hz hzX).sub
    (F.differentiableAt_of_smooth (R.B (R.G hX f)).2 hz)

end RightInverse

/-! ### Holomorphy and simple zeros read in the charts of the family -/

/-- `f : Y → ℂ` is holomorphic at `y`: complex differentiable in every chart of the family
whose source contains `y`. -/
def HolAt (f : Y → ℂ) (y : Y) : Prop :=
  ∀ j, y ∈ (F.chart j).source → DifferentiableAt ℂ (f ∘ (F.chart j).symm) (F.chart j y)

/-- `f` has a simple zero at `y`: `f y = 0` and the derivative in every chart of the family
containing `y` is nonzero. -/
def SimpleZero (f : Y → ℂ) (y : Y) : Prop :=
  f y = 0 ∧ ∀ j, y ∈ (F.chart j).source → deriv (f ∘ (F.chart j).symm) (F.chart j y) ≠ 0

theorem mem_overlap_of_mem_source {j k : ι} {y : Y} (hj : y ∈ (F.chart j).source)
    (hk : y ∈ (F.chart k).source) : F.chart j y ∈ F.overlap j k :=
  ⟨(F.chart j).map_source hj, by
    rw [Set.mem_preimage, (F.chart j).left_inv hj]; exact hk⟩

theorem transition_chart {j k : ι} {y : Y} (hj : y ∈ (F.chart j).source) :
    F.transition j k (F.chart j y) = F.chart k y := by
  simp only [transition, (F.chart j).left_inv hj]

theorem comp_symm_eventuallyEq {f : Y → ℂ} {j k : ι} {y : Y} (hj : y ∈ (F.chart j).source)
    (hk : y ∈ (F.chart k).source) :
    f ∘ (F.chart j).symm =ᶠ[𝓝 (F.chart j y)] (f ∘ (F.chart k).symm) ∘ F.transition j k :=
  Filter.eventually_of_mem ((F.isOpen_overlap j k).mem_nhds (F.mem_overlap_of_mem_source hj hk))
    fun w hw => by simp only [Function.comp_apply, F.symm_transition hw]

theorem HolAt.congr {f g : Y → ℂ} {y : Y} (hf : F.HolAt f y) (h : f =ᶠ[𝓝 y] g) :
    F.HolAt g y := by
  intro j hj
  refine (hf j hj).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (F.chart j).symm (F.chart j y) :=
    (F.chart j).continuousAt_symm ((F.chart j).map_source hj)
  have h' : g =ᶠ[𝓝 ((F.chart j).symm (F.chart j y))] f := by
    rw [(F.chart j).left_inv hj]; exact h.symm
  exact hc.eventually h'

theorem HolAt.mul {f g : Y → ℂ} {y : Y} (hf : F.HolAt f y) (hg : F.HolAt g y) :
    F.HolAt (f * g) y := fun j hj => (hf j hj).mul (hg j hj)

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

theorem deriv_transition_ne_zero {j k : ι} {z : ℂ} (hz : z ∈ F.overlap j k) :
    deriv (F.transition j k) z ≠ 0 := by
  have hzk : F.transition j k z ∈ F.overlap k j := by
    refine ⟨F.transition_mem_target hz, ?_⟩
    rw [Set.mem_preimage, F.symm_transition hz]
    exact (F.chart j).map_target hz.1
  have hev : F.transition k j ∘ F.transition j k =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem ((F.isOpen_overlap j k).mem_nhds hz) fun w hw => by
      show F.chart j ((F.chart k).symm (F.transition j k w)) = w
      rw [F.symm_transition hw]
      exact (F.chart j).right_inv hw.1
  have h1 := hev.deriv_eq
  rw [deriv_comp z (F.differentiableAt_transition hzk) (F.differentiableAt_transition hz),
    deriv_id] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Holomorphy can be checked in one chart. -/
theorem holAt_of_chart {f : Y → ℂ} {y : Y} {k : ι} (hk : y ∈ (F.chart k).source)
    (h : DifferentiableAt ℂ (f ∘ (F.chart k).symm) (F.chart k y)) : F.HolAt f y := by
  intro j hj
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (F.comp_symm_eventuallyEq hj hk)
  rw [← F.transition_chart (k := k) hj] at h
  exact h.comp _ (F.differentiableAt_transition (F.mem_overlap_of_mem_source hj hk))

/-- Simple zeros can be checked in one chart. -/
theorem simpleZero_of_chart {f : Y → ℂ} {y : Y} {k : ι} (hk : y ∈ (F.chart k).source)
    (h0 : f y = 0) (hd : DifferentiableAt ℂ (f ∘ (F.chart k).symm) (F.chart k y))
    (h : deriv (f ∘ (F.chart k).symm) (F.chart k y) ≠ 0) : F.SimpleZero f y := by
  refine ⟨h0, fun j hj => ?_⟩
  have hov := F.mem_overlap_of_mem_source hj hk
  rw [(F.comp_symm_eventuallyEq hj hk).deriv_eq]
  rw [← F.transition_chart (k := k) hj] at hd h
  rw [deriv_comp _ hd (F.differentiableAt_transition hov)]
  exact mul_ne_zero h (F.deriv_transition_ne_zero hov)

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.dzbar_cexp_comp
#print axioms PLaplaceGenus.differentiableAt_complex_of_dzbar_eq_zero
#print axioms PLaplaceGenus.HolChartFamily.exists_dbar_rightInverse_differentiable
#print axioms PLaplaceGenus.HolChartFamily.holAt_of_chart
#print axioms PLaplaceGenus.HolChartFamily.simpleZero_of_chart
