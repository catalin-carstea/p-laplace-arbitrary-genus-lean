import HolomorphicInterpolationBasic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Holomorphic dipoles

For two points `a ≠ b` of a chart `k` of the family whose segment lies in the chart target, we
construct, on an open set `Ω ⊆ interior K` (`K` compact, `Kᶜ` nonempty, covered by the family),
a function with divisor `a - b`: holomorphic on `Ω \ {b}`, with a simple zero at `a`, no other
zeros on `Ω`, and a simple pole at `b` (its local inverse has a simple zero there).

Construction: in the chart, `(z - a)/(z - b)` has the single-valued logarithm
`L = log ((z - a)/(z - b))` off the segment `[a, b]`. With a cutoff `χ = 1` near the segment,
`E = exp (χ L)` (equal to `(z - a)/(z - b)` near the segment, to `1` off the support of `χ`)
satisfies `∂̄ E = E · α` with the smooth compactly supported `(0,1)`-form `α = L ∂̄χ`.
With `u = S α` from Lemma 3, `E · exp (-u)` is holomorphic on `Ω \ {b}`.

* `HolChartFamily.Principal F Ω p q` : the divisor `p - q` is principal on `Ω`, in the above
  sense.
* `HolChartFamily.principal_dipole` : the dipole.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-! ### The planar dipole -/

/-- The Möbius quotient `(z - a)/(z - b)`. -/
def dipoleMobius (a b z : ℂ) : ℂ := (z - a) / (z - b)

/-- Its logarithm, holomorphic off the segment `[a, b]`. -/
def dipoleLog (a b z : ℂ) : ℂ := Complex.log (dipoleMobius a b z)

theorem dipoleMobius_mem_slitPlane {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    dipoleMobius a b z ∈ slitPlane := by
  have hzb : z ≠ b := fun h => hz (h ▸ right_mem_segment ℝ a b)
  have hzb' : z - b ≠ 0 := sub_ne_zero.2 hzb
  rw [mem_slitPlane_iff]
  by_contra h
  rw [not_or, not_lt, not_not] at h
  obtain ⟨hre, him⟩ := h
  set w := dipoleMobius a b z with hwdef
  have hw : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hz' : z - a = w * (z - b) := by
    rw [hwdef, dipoleMobius]; field_simp
  set t : ℝ := -w.re with htdef
  have ht : 0 ≤ t := by rw [htdef]; linarith
  have key : z - a = -(t : ℂ) * (z - b) := by
    rw [hz', hw, htdef]; push_cast; ring
  apply hz
  have h1t : (1 + t) ≠ 0 := by linarith
  have h1t' : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast h1t
  refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, by field_simp, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination -key

theorem isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

section Planar

variable {χ : ℂ → ℂ} {U : Set ℂ} {a b : ℂ}

/-- The `(0,1)`-coefficient `L ∂̄χ` of the dipole. -/
def dipoleForm (χ : ℂ → ℂ) (a b : ℂ) : ℂ → ℂ := fun z => dipoleLog a b z * dzbar χ z

open Classical in
/-- The planar twisting function: `(z - a)/(z - b)` on `U`, `exp (χ L)` elsewhere. -/
def dipoleExp (χ : ℂ → ℂ) (U : Set ℂ) (a b : ℂ) : ℂ → ℂ := fun z =>
  if z ∈ U then dipoleMobius a b z else Complex.exp (χ z * dipoleLog a b z)

theorem dzbar_eq_zero_of_mem_U (hU : IsOpen U) (hχU : EqOn χ 1 U) {z : ℂ} (hz : z ∈ U) :
    dzbar χ z = 0 :=
  dzbar_eq_zero_of_eventuallyEq_const (c := 1)
    (Filter.eventually_of_mem (hU.mem_nhds hz) fun _ hw => hχU hw)

theorem U_subset_tsupport (hχU : EqOn χ 1 U) : U ⊆ tsupport χ := fun z hz =>
  subset_tsupport _ (by simp [hχU hz])

theorem differentiableAt_dipoleMobius {z : ℂ} (hzb : z ≠ b) :
    DifferentiableAt ℂ (dipoleMobius a b) z :=
  ((differentiableAt_id.sub (differentiableAt_const a)).div
    (differentiableAt_id.sub (differentiableAt_const b)) (sub_ne_zero.2 hzb))

theorem differentiableAt_dipoleLog {z : ℂ} (hz : z ∉ segment ℝ a b) :
    DifferentiableAt ℂ (dipoleLog a b) z := by
  have hzb : z ≠ b := fun h => hz (h ▸ right_mem_segment ℝ a b)
  exact (differentiableAt_dipoleMobius hzb).clog (dipoleMobius_mem_slitPlane hz)

theorem contDiffAt_dipoleLog {z : ℂ} (hz : z ∉ segment ℝ a b) :
    ContDiffAt ℝ ∞ (dipoleLog a b) z := by
  have hzb : z ≠ b := fun h => hz (h ▸ right_mem_segment ℝ a b)
  have hm : ContDiffAt ℂ ∞ (dipoleMobius a b) z :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const)
      (sub_ne_zero.2 hzb)
  exact ((contDiffAt_log (dipoleMobius_mem_slitPlane hz)).comp z hm).restrict_scalars ℝ

theorem contDiff_dipoleForm (hχ : ContDiff ℝ ∞ χ) (hU : IsOpen U) (hsU : segment ℝ a b ⊆ U)
    (hχU : EqOn χ 1 U) : ContDiff ℝ ∞ (dipoleForm χ a b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · refine (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [dipoleForm, dzbar_eq_zero_of_mem_U hU hχU hw]
  · exact (contDiffAt_dipoleLog fun h => hz (hsU h)).mul (contDiff_dzbar hχ).contDiffAt

theorem support_dipoleForm_subset : support (dipoleForm χ a b) ⊆ tsupport χ := by
  intro z hz
  by_contra h
  have h0 : dzbar χ z = 0 := by
    rw [dzbar_congr (notMem_tsupport_iff_eventuallyEq.1 h)]; simp [dzbar]
  exact hz (by simp [dipoleForm, h0])

theorem hasCompactSupport_dipoleForm (hχc : HasCompactSupport χ) :
    HasCompactSupport (dipoleForm χ a b) :=
  hχc.mono' support_dipoleForm_subset

theorem tsupport_dipoleForm_subset : tsupport (dipoleForm χ a b) ⊆ tsupport χ :=
  closure_minimal support_dipoleForm_subset (isClosed_tsupport _)

theorem dipoleForm_eq_zero_of_mem_U (hU : IsOpen U) (hχU : EqOn χ 1 U) {z : ℂ} (hz : z ∈ U) :
    dipoleForm χ a b z = 0 := by
  simp [dipoleForm, dzbar_eq_zero_of_mem_U hU hχU hz]

theorem dipoleExp_eventuallyEq_mobius (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    dipoleExp χ U a b =ᶠ[𝓝 z] dipoleMobius a b :=
  Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by simp [dipoleExp, hw]

theorem dipoleExp_eventuallyEq_exp (hχU : EqOn χ 1 U) {z : ℂ}
    (hz : z ∉ segment ℝ a b) :
    dipoleExp χ U a b =ᶠ[𝓝 z] fun w => Complex.exp (χ w * dipoleLog a b w) := by
  refine Filter.eventually_of_mem
    ((isCompact_segment_complex a b).isClosed.isOpen_compl.mem_nhds hz) fun w hw => ?_
  by_cases hwU : w ∈ U
  · have hwa : w ≠ a := fun h => hw (h ▸ left_mem_segment ℝ a b)
    have hwb : w ≠ b := fun h => hw (h ▸ right_mem_segment ℝ a b)
    have hne : dipoleMobius a b w ≠ 0 :=
      div_ne_zero (sub_ne_zero.2 hwa) (sub_ne_zero.2 hwb)
    simp only [dipoleExp, hwU, ↓reduceIte, hχU hwU, Pi.one_apply, one_mul, dipoleLog]
    rw [Complex.exp_log hne]
  · simp [dipoleExp, hwU]

theorem differentiableAt_dipoleExp (hχ : ContDiff ℝ ∞ χ) (hU : IsOpen U)
    (hsU : segment ℝ a b ⊆ U) (hχU : EqOn χ 1 U) {z : ℂ} (hzb : z ≠ b) :
    DifferentiableAt ℝ (dipoleExp χ U a b) z := by
  by_cases hz : z ∈ U
  · exact ((differentiableAt_dipoleMobius hzb).restrictScalars ℝ).congr_of_eventuallyEq
      (dipoleExp_eventuallyEq_mobius hU hz)
  · have hzs : z ∉ segment ℝ a b := fun h => hz (hsU h)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (dipoleExp_eventuallyEq_exp hχU hzs)
    exact ((hχ.differentiable (by simp)).differentiableAt.mul
      ((differentiableAt_dipoleLog hzs).restrictScalars ℝ)).cexp

/-- **The twisting identity** `∂̄ E = E · L ∂̄χ` off `b`. -/
theorem dzbar_dipoleExp (hχ : ContDiff ℝ ∞ χ) (hU : IsOpen U) (hsU : segment ℝ a b ⊆ U)
    (hχU : EqOn χ 1 U) {z : ℂ} (hzb : z ≠ b) :
    dzbar (dipoleExp χ U a b) z = dipoleExp χ U a b z * dipoleForm χ a b z := by
  by_cases hz : z ∈ U
  · rw [dzbar_congr (dipoleExp_eventuallyEq_mobius hU hz),
      dzbar_eq_zero_of_differentiableAt (differentiableAt_dipoleMobius hzb),
      dipoleForm_eq_zero_of_mem_U hU hχU hz, mul_zero]
  · have hzs : z ∉ segment ℝ a b := fun h => hz (hsU h)
    have hχd : DifferentiableAt ℝ χ z := (hχ.differentiable (by simp)).differentiableAt
    have hLd := differentiableAt_dipoleLog hzs
    rw [dzbar_congr (dipoleExp_eventuallyEq_exp hχU hzs),
      dzbar_cexp_comp (g := fun w => χ w * dipoleLog a b w) (hχd.mul (hLd.restrictScalars ℝ)), dzbar_mul hχd (hLd.restrictScalars ℝ),
      dzbar_eq_zero_of_differentiableAt hLd]
    simp [dipoleExp, hz, dipoleForm]
    ring

theorem dipoleExp_ne_zero {z : ℂ} (hza : z ≠ a) (hzb : z ≠ b) : dipoleExp χ U a b z ≠ 0 := by
  unfold dipoleExp
  split_ifs
  · exact div_ne_zero (sub_ne_zero.2 hza) (sub_ne_zero.2 hzb)
  · exact Complex.exp_ne_zero _

theorem dipoleExp_eq_one (hχU : EqOn χ 1 U) {z : ℂ} (hz : z ∉ tsupport χ) :
    dipoleExp χ U a b z = 1 := by
  have hzU : z ∉ U := fun h => hz (U_subset_tsupport hχU h)
  simp [dipoleExp, hzU, image_eq_zero_of_notMem_tsupport hz]

end Planar

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-- **The divisor `p - q` is principal on `Ω`** (for `p ≠ q`): a function `G` holomorphic on
`Ω \ {q}`, with a simple zero at `p` and no other zero on `Ω \ {q}`, and a local inverse `Ginv`
on an open neighbourhood `N ⊆ Ω` of `q` (not containing `p`), holomorphic with a simple zero
at `q`, `G · Ginv = 1` on `N \ {q}`. -/
def Principal (Ω : Set Y) (p q : Y) : Prop :=
  ∃ (G Ginv : Y → ℂ) (N : Set Y), IsOpen N ∧ q ∈ N ∧ N ⊆ Ω ∧ p ∉ N ∧
    (∀ y ∈ Ω, y ≠ q → F.HolAt G y) ∧ (∀ y ∈ Ω, y ≠ p → y ≠ q → G y ≠ 0) ∧
    F.SimpleZero G p ∧ (∀ y ∈ N, F.HolAt Ginv y) ∧ F.SimpleZero Ginv q ∧
    (∀ y ∈ N, y ≠ q → G y * Ginv y = 1)

open Classical in
/-- Extension of a coordinate function of chart `k` by `1`. -/
def chartExtOne (k : ι) (g : ℂ → ℂ) : Y → ℂ := fun y =>
  if y ∈ (F.chart k).source then g (F.chart k y) else 1

open Classical in
/-- The function on `Y` read off a `(0,0)`-coefficient family, using any chart containing the
point. -/
def famFun (u : ι → ℂ → ℂ) : Y → ℂ := fun y =>
  if h : ∃ j, y ∈ (F.chart j).source then u h.choose (F.chart h.choose y) else 0

theorem famFun_eq {u : ι → ℂ → ℂ} (hu : u ∈ F.formSpace 0 0) {y : Y} {j : ι}
    (hj : y ∈ (F.chart j).source) : F.famFun u y = u j (F.chart j y) := by
  have h : ∃ j, y ∈ (F.chart j).source := ⟨j, hj⟩
  simp only [famFun, h, ↓reduceDIte]
  have hov := F.mem_overlap_of_mem_source h.choose_spec hj
  rw [hu _ j _ hov, F.transition_chart h.choose_spec]
  simp

theorem famFun_comp_eventuallyEq {u : ι → ℂ → ℂ} (hu : u ∈ F.formSpace 0 0) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) : F.famFun u ∘ (F.chart j).symm =ᶠ[𝓝 z] u j :=
  Filter.eventually_of_mem ((F.chart j).open_target.mem_nhds hz) fun w hw => by
    simp only [Function.comp_apply, F.famFun_eq hu ((F.chart j).map_target hw),
      (F.chart j).right_inv hw]

theorem exists_source_of_mem {K : Set Y} (hF : F.covers K) {y : Y} (hy : y ∈ K) :
    ∃ j, y ∈ (F.chart j).source := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hF hy)
  exact ⟨j, F.coreSet_subset_source j hj⟩

section Dipole

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y]

variable {F} {k : ι} {χ : ℂ → ℂ} {U : Set ℂ} {a b : ℂ}

/-- The twisting function on `Y` and its `∂̄`. -/
theorem dzbar_chartExtOne (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχt : tsupport χ ⊆ (F.chart k).target) (hU : IsOpen U) (hsU : segment ℝ a b ⊆ U)
    (hχU : EqOn χ 1 U) {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hb : (F.chart j).symm z ≠ (F.chart k).symm b) :
    DifferentiableAt ℝ (F.chartExtOne k (dipoleExp χ U a b) ∘ (F.chart j).symm) z ∧
      dzbar (F.chartExtOne k (dipoleExp χ U a b) ∘ (F.chart j).symm) z =
        F.chartExtOne k (dipoleExp χ U a b) ((F.chart j).symm z) *
          F.push 0 1 k (dipoleForm χ a b) j z := by
  by_cases hzk : z ∈ F.overlap j k
  · have hev : F.chartExtOne k (dipoleExp χ U a b) ∘ (F.chart j).symm =ᶠ[𝓝 z]
        dipoleExp χ U a b ∘ F.transition j k :=
      Filter.eventually_of_mem ((F.isOpen_overlap j k).mem_nhds hzk) fun w hw => by
        have h' : (F.chart j).symm w ∈ (F.chart k).source := hw.2
        simp only [Function.comp_apply, chartExtOne, h', ↓reduceIte]
        rfl
    have hτb : F.transition j k z ≠ b := by
      intro h
      apply hb
      rw [← F.symm_transition hzk, h]
    have hd := differentiableAt_dipoleExp hχ hU hsU hχU hτb
    have hτ := F.differentiableAt_transition hzk
    refine ⟨(hd.comp z (hτ.restrictScalars ℝ)).congr_of_eventuallyEq hev, ?_⟩
    rw [dzbar_congr hev, dzbar_comp hd hτ, dzbar_dipoleExp hχ hU hsU hχU hτb,
      F.push_of_mem 0 1 _ hzk]
    have : F.chartExtOne k (dipoleExp χ U a b) ((F.chart j).symm z) =
        dipoleExp χ U a b (F.transition j k z) := by
      have h' : (F.chart j).symm z ∈ (F.chart k).source := hzk.2
      simp only [chartExtOne, h', ↓reduceIte]
      rfl
    rw [this]
    ring
  · have hys : (F.chart j).symm z ∉ (F.chart k).source := fun h => hzk ⟨hz, h⟩
    set T : Set Y := (F.chart k).symm '' tsupport χ with hT
    have hTc : IsCompact T := F.isCompact_symm_image hχc hχt
    have hyT : (F.chart j).symm z ∉ T := fun h => hys (F.symm_image_subset_source hχt h)
    have hone : ∀ y ∉ T, F.chartExtOne k (dipoleExp χ U a b) y = 1 := by
      intro y hy
      by_cases hyk : y ∈ (F.chart k).source
      · simp only [chartExtOne, hyk, ↓reduceIte]
        refine dipoleExp_eq_one hχU fun h => hy ⟨_, h, (F.chart k).left_inv hyk⟩
      · simp [chartExtOne, hyk]
    have hev : F.chartExtOne k (dipoleExp χ U a b) ∘ (F.chart j).symm =ᶠ[𝓝 z] fun _ => 1 := by
      have hc : ContinuousAt (F.chart j).symm z := (F.chart j).continuousAt_symm hz
      filter_upwards [hc.eventually (hTc.isClosed.isOpen_compl.mem_nhds hyT)] with w hw
      exact hone _ hw
    refine ⟨(differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq hev, ?_⟩
    rw [dzbar_eq_zero_of_eventuallyEq_const hev, F.push_of_notMem 0 1 _ hzk, mul_zero]

variable [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι]

theorem dzbar_neg_fun {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dzbar (fun w => -f w) z = -dzbar f z := by
  have h : (fun w => -f w) = (-1 : ℂ) • f := by funext w; simp
  rw [h, dzbar_const_smul hf]
  ring

/-- **Dipoles.** For `a ≠ b` in the target of chart `k` with `[a, b]` inside the target and the
corresponding points of `Y` in `Ω ⊆ interior K`, the divisor `a - b` is principal on `Ω`. -/
theorem principal_dipole {K Ω : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) {k : ι} {a b : ℂ} (hab : a ≠ b)
    (hseg : segment ℝ a b ⊆ (F.chart k).target) (ha : (F.chart k).symm a ∈ Ω)
    (hb : (F.chart k).symm b ∈ Ω) :
    F.Principal Ω ((F.chart k).symm a) ((F.chart k).symm b) := by
  obtain ⟨χ, hχ, hχc, hχt, U₀, hU₀, hsU₀, hχU₀⟩ :=
    PLaplaceGenus.exists_cutoff (isCompact_segment_complex a b) (F.chart k).open_target hseg
  -- shrink `U` into the target
  set U : Set ℂ := U₀ ∩ (F.chart k).target with hUdef
  have hU : IsOpen U := hU₀.inter (F.chart k).open_target
  have hsU : segment ℝ a b ⊆ U := subset_inter hsU₀ hseg
  have hχU : EqOn χ 1 U := fun z hz => hχU₀ hz.1
  have haT : a ∈ (F.chart k).target := hseg (left_mem_segment ℝ a b)
  have hbT : b ∈ (F.chart k).target := hseg (right_mem_segment ℝ a b)
  have haU : a ∈ U := hsU (left_mem_segment ℝ a b)
  have hbU : b ∈ U := hsU (right_mem_segment ℝ a b)
  -- the form and its correction
  set α : ι → ℂ → ℂ := F.push 0 1 k (dipoleForm χ a b) with hαdef
  have hαs : α ∈ F.smoothFormSpace 0 1 :=
    F.push_mem_smoothFormSpace 0 1 (hasCompactSupport_dipoleForm hχc)
      (tsupport_dipoleForm_subset.trans hχt) (contDiff_dipoleForm hχ hU hsU hχU).contDiffOn
  obtain ⟨S, hSmem, hS⟩ := F.exists_dbar_rightInverse_differentiable hK hKc hF
  have hSα := hS α hαs.1 (fun i => (hαs.2 i).continuousOn.mono (F.coreSlice_subset_target K i))
    (fun i => ((hαs.2 i).of_le (by simp)).mono inter_subset_left)
  set u := S α with hudef
  have hu0 : u ∈ F.formSpace 0 0 := hSmem α
  set E : Y → ℂ := F.chartExtOne k (dipoleExp χ U a b) with hEdef
  set uY : Y → ℂ := F.famFun u with huYdef
  set Gd : Y → ℂ := fun y => E y * Complex.exp (-uY y) with hGd
  set Gi : Y → ℂ := fun y => dipoleMobius b a (F.chart k y) * Complex.exp (uY y) with hGi
  set a' := (F.chart k).symm a
  set b' := (F.chart k).symm b
  have hab' : a' ≠ b' := fun h => hab (by
    have := congrArg (F.chart k) h
    rwa [(F.chart k).right_inv haT, (F.chart k).right_inv hbT] at this)
  -- `u` is holomorphic over `U` (where `α = 0`)
  have hα_U : ∀ z ∈ U, α k z = 0 := by
    intro z hz
    rw [hαdef, F.push_of_mem 0 1 _ (F.self_mem_overlap hz.2), F.transition_self hz.2,
      dipoleForm_eq_zero_of_mem_U hU hχU hz]
    simp
  have hu_hol : ∀ z ∈ U, (F.chart k).symm z ∈ interior K → DifferentiableAt ℂ (u k) z := by
    intro z hz hzK
    obtain ⟨hd, hdz⟩ := hSα k z hz.2 hzK
    exact differentiableAt_complex_of_dzbar_eq_zero hd (by rw [hdz, hα_U z hz])
  -- chart-`k` formulas over `U`
  have hGd_U : ∀ z ∈ U, Gd ((F.chart k).symm z) = dipoleMobius a b z * Complex.exp (-u k z) := by
    intro z hz
    have hzs : (F.chart k).symm z ∈ (F.chart k).source := (F.chart k).map_target hz.2
    simp only [hGd, hEdef, chartExtOne, hzs, ↓reduceIte, (F.chart k).right_inv hz.2, huYdef,
      F.famFun_eq hu0 hzs, dipoleExp, hz, ↓reduceIte]
  have hGi_U : ∀ z ∈ U, Gi ((F.chart k).symm z) = dipoleMobius b a z * Complex.exp (u k z) := by
    intro z hz
    have hzs : (F.chart k).symm z ∈ (F.chart k).source := (F.chart k).map_target hz.2
    simp only [hGi, (F.chart k).right_inv hz.2, huYdef, F.famFun_eq hu0 hzs]
  -- the neighbourhood of `b'`
  set O : Set ℂ := U ∩ {z | z ≠ a} ∩ (F.chart k).symm ⁻¹' Ω with hOdef
  have hO : IsOpen O := by
    have h1 : IsOpen (U ∩ {z | z ≠ a}) := hU.inter isOpen_ne
    have h2 := (F.chart k).continuousOn_symm.isOpen_inter_preimage (F.chart k).open_target hΩ
    have : O = (U ∩ {z | z ≠ a}) ∩ ((F.chart k).target ∩ (F.chart k).symm ⁻¹' Ω) := by
      ext z; simp only [hOdef, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h1.2, h3⟩
      · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [this]; exact h1.inter h2
  have hOT : O ⊆ (F.chart k).target := fun z hz => hz.1.1.2
  set N : Set Y := (F.chart k).symm '' O with hNdef
  have hN : IsOpen N := by
    have h := (F.chart k).symm.isOpen_image_source_inter hO
    have he : (F.chart k).symm.source ∩ O = O := inter_eq_right.2 hOT
    rwa [he] at h
  have hbN : b' ∈ N := ⟨b, ⟨⟨hbU, hab.symm⟩, hb⟩, rfl⟩
  have hNΩ : N ⊆ Ω := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  have haN : a' ∉ N := by
    rintro ⟨z, hz, hza⟩
    apply hz.1.2
    have := congrArg (F.chart k) hza
    rwa [(F.chart k).right_inv (hOT hz), (F.chart k).right_inv haT] at this
  have hΩint : ∀ y ∈ Ω, y ∈ interior K := fun y hy => hΩK hy
  refine ⟨Gd, Gi, N, hN, hbN, hNΩ, haN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- holomorphy of `Gd` off `b'`
    intro y hy hyb
    obtain ⟨j, hj⟩ := F.exists_source_of_mem hF (interior_subset (hΩK hy))
    refine F.holAt_of_chart hj ?_
    set z := F.chart j y
    have hz : z ∈ (F.chart j).target := (F.chart j).map_source hj
    have hzy : (F.chart j).symm z = y := (F.chart j).left_inv hj
    obtain ⟨hEd, hEdz⟩ := dzbar_chartExtOne hχ hχc hχt hU hsU hχU hz (by rw [hzy]; exact hyb)
    obtain ⟨hud, hudz⟩ := hSα j z hz (by rw [hzy]; exact hΩK hy)
    have hev : Gd ∘ (F.chart j).symm =ᶠ[𝓝 z]
        fun w => (E ∘ (F.chart j).symm) w * Complex.exp (-u j w) := by
      filter_upwards [F.famFun_comp_eventuallyEq hu0 hz] with w hw
      simp only [Function.comp_apply, hGd] at hw ⊢
      rw [huYdef, hw]
    have hexpd : DifferentiableAt ℝ (fun w => Complex.exp (-u j w)) z := hud.neg.cexp
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine differentiableAt_complex_of_dzbar_eq_zero (hEd.mul hexpd) ?_
    rw [dzbar_mul hEd hexpd, dzbar_cexp_comp (g := fun w => -u j w) hud.neg, dzbar_neg_fun hud, hudz, hEdz]
    simp only [Function.comp_apply, hzy]
    rw [hαdef]
    ring
  · -- nonvanishing
    intro y _ hya hyb
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    simp only [hEdef, chartExtOne]
    split_ifs with hyk
    · refine dipoleExp_ne_zero ?_ ?_
      · intro h; apply hya; show y = (F.chart k).symm a; rw [← h, (F.chart k).left_inv hyk]
      · intro h; apply hyb; show y = (F.chart k).symm b; rw [← h, (F.chart k).left_inv hyk]
    · exact one_ne_zero
  · -- simple zero at `a'`
    have hak : a' ∈ (F.chart k).source := (F.chart k).map_target haT
    have hca : F.chart k a' = a := (F.chart k).right_inv haT
    have huh := hu_hol a haU (hΩK ha)
    have hev : Gd ∘ (F.chart k).symm =ᶠ[𝓝 a]
        fun z => dipoleMobius a b z * Complex.exp (-u k z) :=
      Filter.eventually_of_mem (hU.mem_nhds haU) fun z hz => hGd_U z hz
    have hm : HasDerivAt (dipoleMobius a b) ((1 * (a - b) - (a - a) * 1) / (a - b) ^ 2) a :=
      ((hasDerivAt_id a).sub_const a).div ((hasDerivAt_id a).sub_const b)
        (sub_ne_zero.2 hab)
    have he : HasDerivAt (fun z => Complex.exp (-u k z))
        (Complex.exp (-u k a) * -deriv (u k) a) a :=
      huh.hasDerivAt.neg.cexp
    have hprod : HasDerivAt (fun z => dipoleMobius a b z * Complex.exp (-u k z)) _ a :=
      hm.mul he
    refine F.simpleZero_of_chart hak ?_ ?_ ?_
    · rw [show a' = (F.chart k).symm a from rfl, hGd_U a haU]
      simp [dipoleMobius]
    · rw [hca]; exact hprod.differentiableAt.congr_of_eventuallyEq hev
    · rw [hca, hev.deriv_eq, hprod.deriv]
      simp only [dipoleMobius, sub_self, zero_div, zero_mul, add_zero, one_mul, sub_zero, mul_one]
      refine mul_ne_zero (div_ne_zero (sub_ne_zero.2 hab) (pow_ne_zero _ (sub_ne_zero.2 hab)))
        (Complex.exp_ne_zero _)
  · -- holomorphy of the local inverse on `N`
    rintro _ ⟨z, hz, rfl⟩
    have hzs : (F.chart k).symm z ∈ (F.chart k).source := (F.chart k).map_target (hOT hz)
    refine F.holAt_of_chart hzs ?_
    rw [(F.chart k).right_inv (hOT hz)]
    have hev : Gi ∘ (F.chart k).symm =ᶠ[𝓝 z]
        fun w => dipoleMobius b a w * Complex.exp (u k w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz.1.1) fun w hw => hGi_U w hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (differentiableAt_dipoleMobius hz.1.2).mul
      (hu_hol z hz.1.1 (hΩK hz.2)).cexp
  · -- simple zero of the local inverse at `b'`
    have hbk : b' ∈ (F.chart k).source := (F.chart k).map_target hbT
    have hcb : F.chart k b' = b := (F.chart k).right_inv hbT
    have huh := hu_hol b hbU (hΩK hb)
    have hev : Gi ∘ (F.chart k).symm =ᶠ[𝓝 b]
        fun z => dipoleMobius b a z * Complex.exp (u k z) :=
      Filter.eventually_of_mem (hU.mem_nhds hbU) fun z hz => hGi_U z hz
    have hm : HasDerivAt (dipoleMobius b a) ((1 * (b - a) - (b - b) * 1) / (b - a) ^ 2) b :=
      ((hasDerivAt_id b).sub_const b).div ((hasDerivAt_id b).sub_const a)
        (sub_ne_zero.2 hab.symm)
    have he : HasDerivAt (fun z => Complex.exp (u k z))
        (Complex.exp (u k b) * deriv (u k) b) b :=
      huh.hasDerivAt.cexp
    have hprod : HasDerivAt (fun z => dipoleMobius b a z * Complex.exp (u k z)) _ b :=
      hm.mul he
    refine F.simpleZero_of_chart hbk ?_ ?_ ?_
    · rw [show b' = (F.chart k).symm b from rfl, hGi_U b hbU]
      simp [dipoleMobius]
    · rw [hcb]; exact hprod.differentiableAt.congr_of_eventuallyEq hev
    · rw [hcb, hev.deriv_eq, hprod.deriv]
      simp only [dipoleMobius, sub_self, zero_div, zero_mul, add_zero, one_mul, sub_zero, mul_one]
      refine mul_ne_zero (div_ne_zero (sub_ne_zero.2 hab.symm)
        (pow_ne_zero _ (sub_ne_zero.2 hab.symm))) (Complex.exp_ne_zero _)
  · -- `Gd · Gi = 1` on `N \ {b'}`
    rintro _ ⟨z, hz, rfl⟩ hzb
    have hzb' : z ≠ b := fun h => hzb (by rw [h])
    have hzT := hOT hz
    rw [hGd_U z hz.1.1, show Gi ((F.chart k).symm z) =
      dipoleMobius b a z * Complex.exp (u k z) from hGi_U z hz.1.1]
    have h1 : z - a ≠ 0 := sub_ne_zero.2 hz.1.2
    have h2 : z - b ≠ 0 := sub_ne_zero.2 hzb'
    have hexp : Complex.exp (-u k z) * Complex.exp (u k z) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [dipoleMobius]
    field_simp
    linear_combination hexp

end Dipole

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.dipoleMobius_mem_slitPlane
#print axioms PLaplaceGenus.dzbar_dipoleExp
#print axioms PLaplaceGenus.HolChartFamily.principal_dipole
