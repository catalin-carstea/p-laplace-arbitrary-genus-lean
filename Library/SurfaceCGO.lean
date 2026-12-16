import SurfaceTransportDNDivergence
import ExponentialSolutionsRegularity

/-!
# Lemma 6 on the surface `M`: CGO solutions of `div (C ∇ ·) = 0`

`C = s² Ns` on `M`; `ψ : M → M°` the push-in, `Y = ConformalOpen hA Q` with `Q` extending the
pushed conformal density of `N` (`N = Ns` on the open half balls).

* **The potential on `Y`** (`HolChartFamily.cgoPotential`): for a smooth positive `S` on `Y` with
  `S ∘ ψ = s`, `Qc_j = ∂ ∂̄ S_j / S_j` in the chart `j`. It is a `(1,1)`-form
  (`cgoPotential_mem`), `C^∞` (`contDiffOn_cgoPotential`) and real (`cgoPotential_im`), i.e. it
  satisfies the hypotheses `hQf`, `hQ` of `exponentialSolutions_smooth`. Since `S` solves
  `∂ ∂̄ S = Qc S` by construction, the transport `chartDivergence_pullback_of_dz_dzbar_eq` applied to
  `S` itself shows that the transported coefficient `q_k = 4 det P |τ'|² Qc` *is* the chart
  potential `chartPotential Ns s k = div (Ns ∇ s)/s` (`chartDivergence_chartPotential_of_common`).
  This is the matching of potentials.
* **Gluing** (`HolChartFamily.cgoGlue`): a `(0,0)` coefficient family is a function on `Y`;
  `expSol` and `expRem` are `(0,0)` families (`expSol_mem`, `expRem_mem`).
* **Smoothness up to `∂M`** (`SurfacePushIn.contMDiff_cgoGlue_toY`): with `ψ M ⊆ interior X`,
  interior-of-`X` regularity of Lemma 6 gives `C^∞` regularity of `u ∘ ψ` on all of `M`.
* **Lemma 6 on `M`** (`SurfacePushIn.exists_surfaceCGO`).

Premise not discharged here: the smooth positive extension `S` of `s ∘ ψ⁻¹` from `ψ M` to `Y`.
-/

open Set Filter Function Complex Metric Bornology TopologicalSpace Matrix
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} (F : HolChartFamily Y ι)

/-- The chart reading of a real function `S` on `Y`, as a complex function. -/
def cgoReading (S : Y → ℝ) (j : ι) (w : ℂ) : ℂ := ((S ((F.chart j).symm w) : ℝ) : ℂ)

/-- **The Liouville potential of `S` on `Y`**, read in chart `j`: `∂ ∂̄ S / S`. -/
def cgoPotential (S : Y → ℝ) (j : ι) (z : ℂ) : ℂ :=
  dz (dzbar (F.cgoReading S j)) z / F.cgoReading S j z

variable {F}

theorem contDiffOn_cgoReading {S : Y → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target) (j : ι) :
    ContDiffOn ℝ ∞ (F.cgoReading S j) (F.chart j).target :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (hS j)

theorem cgoReading_ne_zero {S : Y → ℝ} (hSpos : ∀ y, 0 < S y) (j : ι) (z : ℂ) :
    F.cgoReading S j z ≠ 0 := by
  simp only [cgoReading, ne_eq, Complex.ofReal_eq_zero]
  exact (hSpos _).ne'

/-- `S` solves its own equation `∂ ∂̄ S = Qc S`. -/
theorem dz_dzbar_cgoReading {S : Y → ℝ} (hSpos : ∀ y, 0 < S y) (j : ι) (z : ℂ) :
    dz (dzbar (F.cgoReading S j)) z = F.cgoPotential S j z * F.cgoReading S j z := by
  rw [cgoPotential, div_mul_cancel₀ _ (cgoReading_ne_zero hSpos j z)]

/-- `Qc` is smooth on the chart targets. -/
theorem contDiffOn_cgoPotential {S : Y → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target)
    (hSpos : ∀ y, 0 < S y) (j : ι) :
    ContDiffOn ℝ ∞ (F.cgoPotential S j) (F.chart j).target := by
  have h := (contDiffOn_dz (contDiffOn_dzbar (contDiffOn_cgoReading hS j) (F.chart j).open_target)
    (F.chart j).open_target).mul ((contDiffOn_cgoReading hS j).inv
    fun z _ => cgoReading_ne_zero hSpos j z)
  refine h.congr fun z _ => ?_
  simp only [cgoPotential, div_eq_mul_inv, Pi.inv_apply]

/-- `Qc` is real. -/
theorem cgoPotential_im {S : Y → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target)
    {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target) :
    (F.cgoPotential S j z).im = 0 := by
  have hg : ContDiffAt ℝ 2 (fun w => S ((F.chart j).symm w)) z :=
    ((hS j).contDiffAt ((F.chart j).open_target.mem_nhds hz)).of_le (by simp)
  have hG : ContDiffAt ℝ 2 ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ fun w => S ((F.chart j).symm w)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hg
  have h4 := four_dz_dzbar_eq_laplacian hG
  rw [hg.laplacian_CLM_comp_left] at h4
  have hd : dz (dzbar (F.cgoReading S j)) z =
      (((Laplacian.laplacian (fun w => S ((F.chart j).symm w)) z) / 4 : ℝ) : ℂ) := by
    have : F.cgoReading S j = (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ fun w => S ((F.chart j).symm w) :=
      rfl
    rw [this]
    push_cast
    rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0), mul_comm, h4]
    rfl
  rw [cgoPotential, hd, cgoReading, ← Complex.ofReal_div, Complex.ofReal_im]

/-- `Qc` is the coefficient family of a `(1,1)`-form. -/
theorem cgoPotential_mem [IsManifold 𝓘(ℂ, ℂ) 1 Y] {S : Y → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target) :
    F.cgoPotential S ∈ F.formSpace 1 1 := by
  intro i j z hz
  have hτ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F.transition i j) w :=
    ((F.isOpen_overlap i j).eventually_mem hz).mono fun w hw => F.differentiableAt_transition hw
  have hτz : F.transition i j z ∈ (F.chart j).target := F.transition_mem_target hz
  have hU : ContDiffAt ℝ 2 (F.cgoReading S j) (F.transition i j z) :=
    ((contDiffOn_cgoReading hS j).contDiffAt ((F.chart j).open_target.mem_nhds hτz)).of_le
      (by simp)
  have hev : F.cgoReading S i =ᶠ[𝓝 z] F.cgoReading S j ∘ F.transition i j := by
    filter_upwards [(F.isOpen_overlap i j).eventually_mem hz] with w hw
    simp only [cgoReading, Function.comp_apply, F.symm_transition hw]
  have hdz : dz (dzbar (F.cgoReading S i)) z = dz (dzbar (F.cgoReading S j ∘ F.transition i j)) z :=
    dz_congr (hev.eventuallyEq_nhds.mono fun w hw => dzbar_congr hw)
  have hval : F.cgoReading S i z = F.cgoReading S j (F.transition i j z) := by
    simp only [cgoReading, F.symm_transition hz]
  simp only [cgoPotential]
  rw [hdz, dz_dzbar_comp_holomorphic hτ hU, hval]
  simp only [pow_one]
  ring

/-! ### Gluing a `(0,0)` coefficient family into a function on `Y` -/

variable (F) in
open Classical in
/-- The function on `Y` read off a coefficient family (`0` off the chart sources). -/
def cgoGlue (f : ι → ℂ → ℂ) (y : Y) : ℂ :=
  if h : ∃ j, y ∈ (F.chart j).source then f h.choose (F.chart h.choose y) else 0

theorem cgoGlue_apply {f : ι → ℂ → ℂ} (hf : f ∈ F.formSpace 0 0) {j : ι} {y : Y}
    (hy : y ∈ (F.chart j).source) : F.cgoGlue f y = f j (F.chart j y) := by
  have h : ∃ j, y ∈ (F.chart j).source := ⟨j, hy⟩
  simp only [cgoGlue, h, dite_true]
  set i := h.choose
  have hi : y ∈ (F.chart i).source := h.choose_spec
  have hz : F.chart i y ∈ F.overlap i j := by
    refine ⟨(F.chart i).map_source hi, ?_⟩
    rw [mem_preimage, (F.chart i).left_inv hi]
    exact hy
  have hlaw := hf i j _ hz
  simp only [pow_zero, mul_one] at hlaw
  rw [hlaw, transition, (F.chart i).left_inv hi]

theorem cgoGlue_symm {f : ι → ℂ → ℂ} (hf : f ∈ F.formSpace 0 0) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) : F.cgoGlue f ((F.chart j).symm z) = f j z := by
  rw [cgoGlue_apply hf ((F.chart j).map_target hz), (F.chart j).right_inv hz]

/-- The glued function, read in chart `j`, is `f j` near every point of the target. -/
theorem cgoGlue_comp_symm_eventuallyEq {f : ι → ℂ → ℂ} (hf : f ∈ F.formSpace 0 0) {j : ι}
    {z : ℂ} (hz : z ∈ (F.chart j).target) :
    (fun w => F.cgoGlue f ((F.chart j).symm w)) =ᶠ[𝓝 z] f j := by
  filter_upwards [(F.chart j).open_target.mem_nhds hz] with w hw
  exact cgoGlue_symm hf hw

/-! ### The solution family is a `(0,0)` family -/

namespace ParametrixData

variable [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} {D D' : F.ParametrixData X}

theorem expRem_mem (hX : IsCompact X) (Φ : Y → ℂ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (Qc a : ι → ℂ → ℂ) (k : ℂ) (r : F.SliceSpace X) :
    expRem hX Φ RS RT Qc a k r ∈ F.formSpace 0 0 :=
  RS.S_mem hX _

theorem expSol_mem (hX : IsCompact X) (Φ : Y → ℂ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (Qc : ι → ℂ → ℂ) (aY : Y → ℂ) (k : ℂ)
    (r : F.SliceSpace X) :
    expSol hX Φ RS RT Qc (F.ofFun aY) k r ∈ F.formSpace 0 0 := by
  intro i j z hz
  have hlaw := expRem_mem hX Φ RS RT Qc (F.ofFun aY) k r i j z hz
  simp only [pow_zero, mul_one] at hlaw ⊢
  simp only [expSol, phaseChart, ofFun, hlaw, F.symm_transition hz]

end ParametrixData

end HolChartFamily

/-! ### The Liouville potential matches in the surface charts -/

section Potential

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- If `s` and `f` solve `div (N_i ∇ ·) = K ·` at `q` with the same `K`, and `N = Ns` on the open
half ball, then `f` solves `div (Ns_i ∇ f) = chartPotential Ns s i · f` at `q`. -/
theorem chartDivergence_chartPotential_of_common (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {N : InteriorConformalDensity c} {Ns : SurfaceConductivityDensity c}
    (hNN : ∀ k, ∀ q ∈ (c k).domain, N.coeff k q = Ns.coeff k q)
    {s S' f : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x)
    (hS's : ∀ x, S' x = s x) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {i : ι} {q : ChartPlane} (hq : q ∈ (c i).domain) {K : ℝ}
    (hsK : chartDivergence (fun y => N.coeff i y *ᵥ
        chartGrad ((fun x => ((S' x : ℝ) : ℂ).re) ∘ (c i).coordinates.symm) y) q =
      K * ((S' ((c i).coordinates.symm q) : ℝ) : ℂ).re)
    (hfK : chartDivergence (fun y => N.coeff i y *ᵥ chartGrad (f ∘ (c i).coordinates.symm) y) q =
      K * f ((c i).coordinates.symm q)) :
    chartDivergence (fun x => Ns.coeff i x *ᵥ surfaceChartCovector f (c i) x) q =
      chartPotential Ns s i q * f ((c i).coordinates.symm q) := by
  have e : ∀ g : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g →
      (fun x => Ns.coeff i x *ᵥ surfaceChartCovector g (c i) x) =ᶠ[𝓝 q]
        fun y => N.coeff i y *ᵥ chartGrad (g ∘ (c i).coordinates.symm) y := by
    intro g hg
    filter_upwards [(c i).domain.isOpen.mem_nhds hq] with y hy
    rw [surfaceChartCovector_eq_chartGrad hc hg hy, hNN i y hy]
  have hS'fun : (fun x => ((S' x : ℝ) : ℂ).re) = s := funext fun x => by simp [hS's]
  rw [hS'fun, Complex.ofReal_re, hS's] at hsK
  rw [chartDivergence_congr (e f hf), hfK, chartPotential, chartDivergence_congr (e s hs), hsK]
  have := (hspos ((c i).coordinates.symm q)).ne'
  field_simp

end Potential

/-! ### Lemma 6 on `M` -/

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

include hψ in
theorem continuous_toY : Continuous (toY hA hU (Q := Q)) :=
  hψ.continuous.subtype_mk _

include hψ in
/-- A chart of `Y`, read along `ψ`, is smooth on `M` (boundary included). -/
theorem contMDiffAt_chart_toY {e : OpenPartialHomeomorph (ConformalOpen hA Q) ℂ}
    (he : e ∈ atlas ℂ (ConformalOpen hA Q)) {x : M} (hx : toY hA hU x ∈ e.source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun y => e (toY hA hU y)) x := by
  have hf : ∀ᶠ y in 𝓝 (toY hA hU x), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e y :=
    Filter.Eventually.mono (e.open_source.mem_nhds hx) fun y hy => mdifferentiableAt_atlas he hy
  have h := (ConformalOpen.contMDiffAt_extendFun hA e (toY hA hU x) hf).comp x (hψ x)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact (ConformalOpen.extendFun_val hA e (toY hA hU y)).symm

variable {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'} {X : Set (ConformalOpen hA Q)}

include hψ in
/-- **Smoothness up to the boundary of a glued family along `ψ`.** If `ψ M ⊆ interior X` and
the family `f` is `C^∞` over `interior X` in every chart, then `f ∘ ψ` is `C^∞` on `M`. -/
theorem contMDiff_cgoGlue_toY (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X)
    {f : ι' → ℂ → ℂ} (hf : f ∈ F.formSpace 0 0)
    (hsm : ∀ j, ContDiffOn ℝ ∞ (f j) (F.interiorSlice X j)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => F.cgoGlue f (toY hA hU x)) := by
  intro x
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hF (interior_subset (hψX x)))
  have hxs : toY hA hU x ∈ (F.chart j).source := F.coreSet_subset_source j hj
  have hp : F.chart j (toY hA hU x) ∈ F.interiorSlice X j := by
    refine ⟨(F.chart j).map_source hxs, ?_⟩
    rw [mem_preimage, (F.chart j).left_inv hxs]
    exact hψX x
  have hexp : ContDiffAt ℝ ∞ (f j) (F.chart j (toY hA hU x)) :=
    (hsm j).contDiffAt ((F.isOpen_interiorSlice X j).mem_nhds hp)
  have h := hexp.comp_contMDiffAt (f := fun y => F.chart j (toY hA hU y))
    (contMDiffAt_chart_toY hA hψ hU (F.chart_mem_atlas j) hxs)
  refine h.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 x, toY hA hU y ∈ (F.chart j).source :=
    (continuous_toY hA hψ hU).continuousAt.preimage_mem_nhds
      ((F.chart j).open_source.mem_nhds hxs)
  filter_upwards [hev] with y hy
  exact HolChartFamily.cgoGlue_apply hf hy

variable [Fintype ι']

open HolChartFamily HolChartFamily.ParametrixData in
/-- **Lemma 6 on `M` (CGO solutions on the surface with boundary).**

Data: the push-in `ψ : M → M°` with an open conformal density `Q` on `U ⊇ ψ M` extending the
pushed density of `N` (so `Y = ConformalOpen hA Q` is an open Riemann surface containing `ψ M`), a
finite holomorphic chart family `F` of `Y` covering a compact `X` with `ψ M ⊆ interior X`, the
finite-rank corrections `RS`, `RT` of Lemma 6, an oscillating holomorphic phase `Φ` and a
holomorphic amplitude `aY` on `Y`; a smooth conductivity `C = s² Ns` on `M` with `Ns = N` on the
open half balls; and a smooth positive `S` on `Y` extending `s` along `ψ` (`S ∘ ψ = s`).

The potential on `Y` is the Liouville potential `Qc = ∂ ∂̄ S / S` of `S` (`cgoPotential`), a smooth
real `(1,1)`-form; along `ψ` it is the potential `chartPotential Ns s` of `M`.

Conclusion: functions `u_k, ρ_k : M → ℂ` with
* `u_k = e^{kΦ∘ψ} (a∘ψ + ρ_k)` on `M`;
* for `|k|` large, `u_k` and `ρ_k` are `C^∞` on `M`, boundary included;
* for `|k|` large, `re u_k / s` and `im u_k / s` solve `div (C_i ∇ ·) = 0` in every surface chart;
* `sup_M |ρ_k| → 0`;
* `ρ_k = ρY_k ∘ ψ` with `|k|⁻¹ ‖d ρY_k‖ → 0` uniformly on compact sets of chart coordinates over
  `interior X ⊇ ψ M`. -/
theorem exists_surfaceCGO
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (hX : IsCompact X) (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X)
    {D D' : F.ParametrixData X} (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    {aY : ConformalOpen hA Q → ℂ} (ha : ∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target)
    {Ns : SurfaceConductivityDensity c} (hNs : Ns.IsSmooth c)
    (hNN : ∀ k, ∀ q ∈ (c k).domain, N.coeff k q = Ns.coeff k q)
    {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x)
    {C : SurfaceConductivityDensity c} (hC : C.IsScalarMultiple Ns s)
    {S : ConformalOpen hA Q → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target)
    (hSpos : ∀ y, 0 < S y) (hSs : ∀ x, S (toY hA hU x) = s x) :
    ∃ (u ρ : ℂ → M → ℂ) (ρY : ℂ → ConformalOpen hA Q → ℂ),
      (∀ k x, u k x = cexp (k * Φ (toY hA hU x)) * (aY (toY hA hU x) + ρ k x)) ∧
      (∀ k x, ρ k x = ρY k (toY hA hU x)) ∧
      (∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u k)) ∧
      (∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (ρ k)) ∧
      (∀ᶠ k in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C.coeff i x *ᵥ
          surfaceChartCovector (fun y => (u k y).re / s y) (c i) x) q = 0 ∧
        chartDivergence (fun x => C.coeff i x *ᵥ
          surfaceChartCovector (fun y => (u k y).im / s y) (c i) x) q = 0) ∧
      (∀ ε > 0, ∀ᶠ k in cobounded ℂ, ∀ x, ‖ρ k x‖ ≤ ε) ∧
      (∀ j (K : Set ℂ), IsCompact K → K ⊆ F.interiorSlice X j → ∀ ε > 0,
        ∀ᶠ k in cobounded ℂ, ∀ z ∈ K,
          ‖fderiv ℝ (fun w => ρY k ((F.chart j).symm w)) z‖ ≤ ε * ‖k‖) := by
  obtain ⟨r, hr, hr0, hb, hsm, heq, hgrad⟩ := exponentialSolutions_smooth hX hF hΦ RS RT
    (cgoPotential_mem hS) (contDiffOn_cgoPotential hS hSpos) (F.ofFun_mem aY) ha
  set uY : ℂ → ConformalOpen hA Q → ℂ :=
    fun k => F.cgoGlue (expSol hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k)) with huY
  set ρY : ℂ → ConformalOpen hA Q → ℂ :=
    fun k => F.cgoGlue (expRem hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k)) with hρY
  have hsol := fun k => expSol_mem hX Φ RS RT (F.cgoPotential S) aY k (r k)
  have hrem := fun k => expRem_mem hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k)
  -- every point of `ψ M` lies in a chart, over `interior X`
  have hcov : ∀ x : M, ∃ j, toY hA hU x ∈ (F.chart j).source ∧
      F.chart j (toY hA hU x) ∈ F.interiorSlice X j := by
    intro x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF (interior_subset (hψX x)))
    have hxs : toY hA hU x ∈ (F.chart j).source := F.coreSet_subset_source j hj
    refine ⟨j, hxs, (F.chart j).map_source hxs, ?_⟩
    rw [mem_preimage, (F.chart j).left_inv hxs]
    exact hψX x
  -- smoothness of `u_k` along `ψ`
  have hsmu : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => uY k (toY hA hU x)) := by
    filter_upwards [hsm] with k hk
    exact contMDiff_cgoGlue_toY hA hψ hU hF hψX (hsol k)
      (fun j => contDiffOn_expSol (n := ⊤) hΦ ha hk j)
  refine ⟨fun k x => uY k (toY hA hU x), fun k x => ρY k (toY hA hU x), ρY, ?_, fun _ _ => rfl,
    hsmu, ?_, ?_, ?_, ?_⟩
  · -- the representation
    intro k x
    obtain ⟨j, hxs, -⟩ := hcov x
    simp only [huY, hρY, cgoGlue_apply (hsol k) hxs, cgoGlue_apply (hrem k) hxs, expSol,
      phaseChart, ofFun, (F.chart j).left_inv hxs]
  · filter_upwards [hsm] with k hk
    exact contMDiff_cgoGlue_toY hA hψ hU hF hψX (hrem k) hk
  · -- the equations
    filter_upwards [hsm, heq, hsmu] with k hk hke hku
    intro i q hq
    have hq' := hq
    rw [← SetLike.mem_coe, ← (c i).coordinates_image_source_interior (hA.mem_atlas i)] at hq'
    obtain ⟨x, ⟨hxs, hxint⟩, rfl⟩ := hq'
    obtain ⟨Di, rfl, hxD⟩ := exists_isothermalChartData N (hA.mem_atlas i) hxs hxint
    set xI : ConformalInterior hA N := ConformalInterior.mk x hxint
    have hne : Nonempty (surfaceInteriorOpens M) := ⟨⟨x, hxint⟩⟩
    obtain ⟨j, hys, hp⟩ := hcov x
    have hy : embedY hA N hU xI ∈ (F.chart j).source := hys
    have hpt : F.chart j (embedY hA N hU xI) ∈ (F.chart j).target := (F.chart j).map_source hy
    have hpX : (F.chart j).symm (F.chart j (embedY hA N hU xI)) ∈ interior X := hp.2
    -- the solution
    have hev := cgoGlue_comp_symm_eventuallyEq (hsol k) hpt
    have hUc : ContDiffAt ℝ 2 (uY k ∘ (F.chart j).symm) (F.chart j (embedY hA N hU xI)) :=
      ((((contDiffOn_expSol (n := ⊤) hΦ ha hk j).contDiffAt
        ((F.isOpen_interiorSlice X j).mem_nhds hp)).of_le (by simp))).congr_of_eventuallyEq hev
    have hUeq : dz (dzbar (uY k ∘ (F.chart j).symm)) (F.chart j (embedY hA N hU xI)) =
        (F.cgoPotential S) j (F.chart j (embedY hA N hU xI)) *
          (uY k ∘ (F.chart j).symm) (F.chart j (embedY hA N hU xI)) := by
      have hev' : uY k ∘ (F.chart j).symm =ᶠ[𝓝 (F.chart j (embedY hA N hU xI))]
          expSol hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k) j := hev
      rw [dz_congr (hev'.eventuallyEq_nhds.mono fun w hw => dzbar_congr hw),
        hke j _ hpt hpX]
      exact congrArg _ (cgoGlue_symm (hsol k) hpt).symm
    have hQr : (F.cgoPotential S j (F.chart j (embedY hA N hU xI))).im = 0 := cgoPotential_im hS hpt
    obtain ⟨ha1, ha2⟩ := chartDivergence_pullback_of_dz_dzbar_eq hA hψ hinj hint hbij hor N hU hQ
      (uY k) hku Di hne (x := xI) hxD (F.chart_mem_atlas j) hy hUc hUeq hQr
    -- the scale
    have hSm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun y => ((S (toY hA hU y) : ℝ) : ℂ)) := by
      have : (fun y => ((S (toY hA hU y) : ℝ) : ℂ)) = fun y => ((s y : ℝ) : ℂ) :=
        funext fun y => by rw [hSs]
      rw [this]
      exact Complex.ofRealCLM.contDiff.comp_contMDiff hs
    have hSc : ContDiffAt ℝ 2 ((fun y => ((S y : ℝ) : ℂ)) ∘ (F.chart j).symm)
        (F.chart j (embedY hA N hU xI)) :=
      ((contDiffOn_cgoReading hS j).contDiffAt ((F.chart j).open_target.mem_nhds hpt)).of_le
        (by simp)
    have hSeq : dz (dzbar ((fun y => ((S y : ℝ) : ℂ)) ∘ (F.chart j).symm))
        (F.chart j (embedY hA N hU xI)) = (F.cgoPotential S) j (F.chart j (embedY hA N hU xI)) *
          ((fun y => ((S y : ℝ) : ℂ)) ∘ (F.chart j).symm) (F.chart j (embedY hA N hU xI)) :=
      dz_dzbar_cgoReading hSpos j _
    obtain ⟨hb1, -⟩ := chartDivergence_pullback_of_dz_dzbar_eq hA hψ hinj hint hbij hor N hU hQ
      (fun y => ((S y : ℝ) : ℂ)) hSm Di hne (x := xI) hxD (F.chart_mem_atlas j) hy hSc hSeq hQr
    have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => (uY k (toY hA hU y)).re) :=
      Complex.reCLM.contDiff.comp_contMDiff hku
    have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => (uY k (toY hA hU y)).im) :=
      Complex.imCLM.contDiff.comp_contMDiff hku
    exact ⟨chartDivergence_conformalQuotient hA.mem_atlas Ns hNs hs hre hspos hC hq
        (chartDivergence_chartPotential_of_common hA.mem_atlas hNN hs hspos
          (S' := fun y => S (toY hA hU y)) hSs hre hq hb1 ha1),
      chartDivergence_conformalQuotient hA.mem_atlas Ns hNs hs him hspos hC hq
        (chartDivergence_chartPotential_of_common hA.mem_atlas hNN hs hspos
          (S' := fun y => S (toY hA hU y)) hSs him hq hb1 ha2)⟩
  · -- the sup bound
    intro ε hε
    filter_upwards [hb, hr0.eventually (Iio_mem_nhds hε)] with k hk hkε x
    obtain ⟨j, hxs, hp⟩ := hcov x
    show ‖ρY k (toY hA hU x)‖ ≤ ε
    simp only [hρY]
    rw [cgoGlue_apply (hrem k) hxs]
    refine (hk j _ hp.1 (interior_subset hp.2)).trans (le_of_lt hkε)
  · -- the gradient bound
    intro j K hK hKX ε hε
    filter_upwards [hgrad j K hK hKX ε hε] with k hk z hz
    rw [(cgoGlue_comp_symm_eventuallyEq (hrem k) (hKX hz).1).fderiv_eq]
    exact hk z hz

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.cgoPotential_mem
#print axioms PLaplaceGenus.HolChartFamily.contDiffOn_cgoPotential
#print axioms PLaplaceGenus.HolChartFamily.cgoPotential_im
#print axioms PLaplaceGenus.HolChartFamily.cgoGlue_apply
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.expSol_mem
#print axioms PLaplaceGenus.chartDivergence_chartPotential_of_common
#print axioms PLaplaceGenus.SurfacePushIn.contMDiff_cgoGlue_toY
#print axioms PLaplaceGenus.SurfacePushIn.exists_surfaceCGO
