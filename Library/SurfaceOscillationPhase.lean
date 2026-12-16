import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RingTheory.Norm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Planar Riemann-Lebesgue lemma for a holomorphic phase (import-compatible copy)

This file reproduces verbatim the proofs of `PhaseOscillationA` … `PhaseOscillationE`, in the
namespace `PLaplaceGenus.SurfacePhase`, with the single import change
`Mathlib.RingTheory.Norm.Basic` ↦ `Proof.FoundationSupplement.Mathlib.RingTheory.Norm.Basic`.
The original import clashes (`Polynomial.SplittingFieldAux.algebra`) with the supplement modules
used by the Cauchy-operator files, so the original files cannot be imported alongside them.

Main result: `PLaplaceGenus.SurfacePhase.tendsto_integral_exp_holomorphic_phase`.
-/


open MeasureTheory Filter Topology Set Bornology
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus.SurfacePhase

/-- Real derivative of a complex-differentiable map: multiplication by `c`. -/
def phaseFDeriv (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (((1 : ℂ →L[ℂ] ℂ).smulRight c : ℂ →L[ℂ] ℂ)).restrictScalars ℝ

theorem phaseFDeriv_det_ne_zero {c : ℂ} (hc : c ≠ 0) : (phaseFDeriv c).det ≠ 0 := by
  have h : (phaseFDeriv c : ℂ →ₗ[ℝ] ℂ) = LinearMap.mulLeft ℝ c := by
    ext z
    simp [phaseFDeriv, mul_comm]
  have : (phaseFDeriv c).det = Algebra.norm ℝ c := by
    rw [ContinuousLinearMap.det, h, Algebra.norm_apply]; rfl
  rw [this]
  exact Algebra.norm_ne_zero_iff.mpr hc


/-- Frequency vector attached to `k`. -/
def phaseFreq (k : ℂ) : ℂ := ⟨-k.im / Real.pi, -k.re / Real.pi⟩

theorem phase_exp_eq (k ξ : ℂ) :
    Complex.exp (k * ξ - conj (k * ξ)) =
      (Real.fourierChar (-(inner ℝ ξ (phaseFreq k))) : ℂ) := by
  rw [Real.fourierChar_apply, Complex.sub_conj]
  congr 1
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [phaseFreq, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.mul_im]
  apply Complex.ext <;> simp
  field_simp

theorem tendsto_phaseFreq : Tendsto phaseFreq (cobounded ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have : ∀ k, ‖phaseFreq k‖ = ‖k‖ / Real.pi := by
    intro k
    have : phaseFreq k = (-1 / Real.pi : ℝ) • (Complex.I * conj k) := by
      apply Complex.ext <;> simp [phaseFreq, div_eq_inv_mul]
    rw [this, norm_smul]
    simp [abs_of_pos Real.pi_pos]
    ring
  simp_rw [this]
  exact (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id).atTop_div_const Real.pi_pos

theorem tendsto_integral_phase {H : ℂ → ℂ} :
    Tendsto (fun k : ℂ => ∫ ξ, Complex.exp (k * ξ - conj (k * ξ)) * H ξ) (cobounded ℂ) (𝓝 0) := by
  have h := (tendsto_integral_exp_inner_smul_cocompact H).comp tendsto_phaseFreq
  refine h.congr fun k => ?_
  simp only [Function.comp, phase_exp_eq]
  rfl

end PLaplaceGenus.SurfacePhase


open MeasureTheory Filter Topology Set Bornology
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus.SurfacePhase

/-- Core case: change of variables on a measurable set where `F` is injective with nonvanishing
derivative, then the Riemann-Lebesgue lemma. -/
theorem tendsto_integral_phase_of_injOn {F : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hdiff : ∀ w ∈ s, DifferentiableAt ℂ F w) (hne : ∀ w ∈ s, deriv F w ≠ 0)
    (hinj : InjOn F s) {f : ℂ → ℂ} (hf : Integrable f) (hzero : ∀ w ∉ s, f w = 0) :
    Tendsto (fun k : ℂ => ∫ w, Complex.exp (k * F w - conj (k * F w)) * f w)
      (cobounded ℂ) (𝓝 0) := by
  classical
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun w => phaseFDeriv (deriv F w)
  have hf' : ∀ x ∈ s, HasFDerivWithinAt F (f' x) s x := fun x hx =>
    ((hdiff x hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  let J : ℂ → ℝ := fun w => |(f' w).det|
  have hJ : ∀ w ∈ s, 0 < J w := fun w hw =>
    abs_pos.mpr (phaseFDeriv_det_ne_zero (hne w hw))
  let g : ℂ → ℂ := Function.invFunOn F s
  have hg : ∀ x ∈ s, g (F x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  let h : ℂ → ℂ := fun ξ => (((J (g ξ))⁻¹ : ℝ) : ℂ) * f (g ξ)
  have hh : ∀ x ∈ s, J x • h (F x) = f x := by
    intro x hx
    simp only [h, hg x hx, Complex.real_smul]
    have : (J x : ℂ) ≠ 0 := by exact_mod_cast (hJ x hx).ne'
    push_cast
    field_simp
  have hmeas : MeasurableSet (F '' s) :=
    hs.image_of_continuousOn_injOn
      (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) hinj
  have hint : IntegrableOn h (F '' s) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf' hinj]
    refine (hf.integrableOn (s := s)).congr_fun (fun x hx => (hh x hx).symm) hs
  have hHint : Integrable ((F '' s).indicator h) := (integrable_indicator_iff hmeas).mpr hint
  refine (tendsto_integral_phase (H := (F '' s).indicator h)).congr fun k => ?_
  have e1 : ∫ ξ, Complex.exp (k * ξ - conj (k * ξ)) * (F '' s).indicator h ξ
      = ∫ ξ in F '' s, Complex.exp (k * ξ - conj (k * ξ)) * h ξ := by
    rw [← integral_indicator hmeas]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ F '' s <;> simp [indicator, hξ]
  rw [e1, integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj]
  have e2 : ∫ x in s, |(f' x).det| • (Complex.exp (k * F x - conj (k * F x)) * h (F x))
      = ∫ x in s, Complex.exp (k * F x - conj (k * F x)) * f x := by
    refine setIntegral_congr_fun hs fun x hx => ?_
    show |(f' x).det| • _ = _
    rw [← hh x hx]
    simp only [J, Complex.real_smul]
    ring
  rw [e2, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  simp [hzero x hx]

end PLaplaceGenus.SurfacePhase


open MeasureTheory Filter Topology Set Bornology
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus.SurfacePhase

/-- Local injectivity of a holomorphic map near a point of nonvanishing derivative. -/
theorem exists_open_injOn_of_deriv_ne_zero {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {w : ℂ} (hw : w ∈ U) (hne : deriv F w ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧ InjOn F V := by
  have hA : AnalyticAt ℂ F w := hF.analyticAt (hU.mem_nhds hw)
  have hs := hA.hasStrictDerivAt
  have hs' := hs.hasStrictFDerivAt_equiv hne
  let P := hs'.toOpenPartialHomeomorph F
  refine ⟨P.source, P.open_source, hs'.mem_toOpenPartialHomeomorph_source, ?_⟩
  have := P.injOn
  rwa [hs'.toOpenPartialHomeomorph_coe] at this

theorem norm_phase_exp (k z : ℂ) : ‖Complex.exp (k * z - conj (k * z))‖ = 1 := by
  rw [Complex.norm_exp, Complex.sub_conj]
  simp

/-- Integrability of the oscillatory integrand for `f` supported in the set `U` where `F` is
continuous. -/
theorem integrable_phase_mul {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : ContinuousOn F U)
    (k : ℂ) {g : ℂ → ℂ} (hg : Integrable g) (hzero : ∀ w ∉ U, g w = 0) :
    Integrable fun w => Complex.exp (k * F w - conj (k * F w)) * g w := by
  have hE : ContinuousOn (fun w => Complex.exp (k * F w - conj (k * F w))) U := by
    refine Complex.continuous_exp.comp_continuousOn ?_
    exact (continuousOn_const.mul hF).sub
      (Complex.continuous_conj.comp_continuousOn (continuousOn_const.mul hF))
  have h1 : AEStronglyMeasurable (fun w => Complex.exp (k * F w - conj (k * F w)))
      (volume.restrict U) := hE.aestronglyMeasurable hU.measurableSet
  have h2 : AEStronglyMeasurable
      (fun w => Complex.exp (k * F w - conj (k * F w)) * g w) volume := by
    have h3 : AEStronglyMeasurable
        (fun w => Complex.exp (k * F w - conj (k * F w)) * g w) (volume.restrict U) :=
      h1.mul hg.aestronglyMeasurable.restrict
    have h4 : AEStronglyMeasurable
        (U.indicator fun w => Complex.exp (k * F w - conj (k * F w)) * g w) volume :=
      (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr h3
    refine h4.congr (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ U
    · simp [indicator, hw]
    · simp [indicator, hw, hzero w hw]
  refine hg.norm.mono' h2 (ae_of_all _ fun w => ?_)
  rw [norm_mul, norm_phase_exp, one_mul]

end PLaplaceGenus.SurfacePhase


open MeasureTheory Filter Topology Set Bornology
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus.SurfacePhase

/-- The regular set of a holomorphic map on `U`. -/
def phaseRegular (F : ℂ → ℂ) (U : Set ℂ) : Set ℂ := {w | w ∈ U ∧ deriv F w ≠ 0}

theorem measurableSet_phaseRegular (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet (phaseRegular F U) := by
  have : MeasurableSet {w | deriv F w ≠ 0} :=
    (measurable_deriv F) (measurableSet_singleton (0 : ℂ)).compl
  exact hU.measurableSet.inter this

theorem exists_countable_injOn_cover {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) :
    ∃ Vs : ℕ → Set ℂ, (∀ i, MeasurableSet (Vs i)) ∧ (∀ i, InjOn F (Vs i)) ∧
      (∀ i, Vs i ⊆ phaseRegular F U) ∧ phaseRegular F U ⊆ ⋃ i, Vs i := by
  classical
  have key : ∀ x : ℂ, ∃ V : Set ℂ, x ∈ phaseRegular F U → IsOpen V ∧ x ∈ V ∧ InjOn F V := by
    intro x
    by_cases hx : x ∈ phaseRegular F U
    · obtain ⟨V, h1, h2, h3⟩ := exists_open_injOn_of_deriv_ne_zero hU hF hx.1 hx.2
      exact ⟨V, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose Vx hVx using key
  obtain ⟨t, htW, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := phaseRegular F U) (f := Vx) (fun x hx => by
      have := hVx x hx
      exact mem_nhdsWithin_of_mem_nhds (this.1.mem_nhds this.2.1))
  obtain ⟨u, hu⟩ := (htc.insert 0).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun i => if u i ∈ phaseRegular F U then Vx (u i) ∩ phaseRegular F U else ∅,
    ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact (hVx _ h).1.measurableSet.inter (measurableSet_phaseRegular F hU)
    · exact MeasurableSet.empty
  · intro i
    dsimp only
    split_ifs with h
    · exact (hVx _ h).2.2.mono inter_subset_left
    · simp
  · intro i
    dsimp only
    split_ifs with h
    · exact inter_subset_right
    · exact empty_subset _
  · intro w hw
    have := hcov hw
    simp only [mem_iUnion] at this
    obtain ⟨x, hxt, hwx⟩ := this
    have hxmem : x ∈ range u := by rw [← hu]; exact mem_insert_of_mem _ hxt
    obtain ⟨i, rfl⟩ := hxmem
    have hxW : u i ∈ phaseRegular F U := by
      exact htW hxt
    simp only [mem_iUnion]
    exact ⟨i, by simp [hxW, hwx, hw]⟩


/-- Finite unions of the cover. -/
def phaseBlock (Vs : ℕ → Set ℂ) (N : ℕ) : Set ℂ := ⋃ i ∈ Finset.range N, Vs i

theorem measurableSet_phaseBlock {Vs : ℕ → Set ℂ} (hm : ∀ i, MeasurableSet (Vs i)) (N : ℕ) :
    MeasurableSet (phaseBlock Vs N) :=
  Finset.measurableSet_biUnion _ fun i _ => hm i

theorem phaseBlock_subset {Vs : ℕ → Set ℂ} {W : Set ℂ} (hW : ∀ i, Vs i ⊆ W) (N : ℕ) :
    phaseBlock Vs N ⊆ W := by
  intro w hw
  simp only [phaseBlock, mem_iUnion] at hw
  obtain ⟨i, -, hi⟩ := hw
  exact hW i hi

theorem phaseBlock_succ (Vs : ℕ → Set ℂ) (N : ℕ) :
    phaseBlock Vs (N + 1) = Vs N ∪ phaseBlock Vs N := by
  simp [phaseBlock, Finset.range_add_one]

theorem tendsto_phase_block {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {Vs : ℕ → Set ℂ} (hm : ∀ i, MeasurableSet (Vs i))
    (hinj : ∀ i, InjOn F (Vs i)) (hW : ∀ i, Vs i ⊆ phaseRegular F U)
    {f : ℂ → ℂ} (hf : Integrable f) (N : ℕ) :
    Tendsto (fun k : ℂ => ∫ w, Complex.exp (k * F w - conj (k * F w)) *
      (phaseBlock Vs N).indicator f w) (cobounded ℂ) (𝓝 0) := by
  induction N with
  | zero =>
    simp [phaseBlock]
  | succ N ih =>
    have hBm := measurableSet_phaseBlock hm N
    have hsm : MeasurableSet (Vs N \ phaseBlock Vs N) := (hm N).diff hBm
    have hsub : ∀ s : Set ℂ, s ⊆ phaseRegular F U → ∀ w ∉ U, s.indicator f w = 0 :=
      fun s hs w hw => indicator_of_notMem (fun h => hw (hs h).1) _
    have hB : phaseBlock Vs N ⊆ phaseRegular F U := phaseBlock_subset hW N
    have hs2 : Vs N \ phaseBlock Vs N ⊆ phaseRegular F U := sdiff_subset.trans (hW N)
    have core := tendsto_integral_phase_of_injOn (F := F) hsm
      (fun w hw => hF.differentiableAt (hU.mem_nhds (hs2 hw).1))
      (fun w hw => (hs2 hw).2) ((hinj N).mono sdiff_subset)
      (f := (Vs N \ phaseBlock Vs N).indicator f) (hf.indicator hsm)
      (fun w hw => indicator_of_notMem hw _)
    have eq : (fun k : ℂ => ∫ w, Complex.exp (k * F w - conj (k * F w)) *
        (phaseBlock Vs (N + 1)).indicator f w) = fun k =>
        (∫ w, Complex.exp (k * F w - conj (k * F w)) * (phaseBlock Vs N).indicator f w) +
        ∫ w, Complex.exp (k * F w - conj (k * F w)) *
          (Vs N \ phaseBlock Vs N).indicator f w := by
      funext k
      rw [← integral_add
        (integrable_phase_mul hU hF.continuousOn k (hf.indicator hBm) (hsub _ hB))
        (integrable_phase_mul hU hF.continuousOn k (hf.indicator hsm) (hsub _ hs2))]
      congr 1
      funext w
      rw [← mul_add, phaseBlock_succ]
      congr 1
      by_cases hb : w ∈ phaseBlock Vs N <;> by_cases hv : w ∈ Vs N <;>
        simp [indicator, hb, hv]
    rw [eq]
    simpa using ih.add core

end PLaplaceGenus.SurfacePhase


open MeasureTheory Filter Topology Set Bornology
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus.SurfacePhase

/-- Riemann-Lebesgue for a holomorphic phase and an integrable function supported in the
regular set. -/
theorem tendsto_integral_phase_of_support_regular {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {f : ℂ → ℂ} (hf : Integrable f)
    (hz : ∀ w ∉ phaseRegular F U, f w = 0) :
    Tendsto (fun k : ℂ => ∫ w, Complex.exp (k * F w - conj (k * F w)) * f w)
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨Vs, hm, hinj, hW, hcov⟩ := exists_countable_injOn_cover hU hF
  have hzU : ∀ w ∉ U, f w = 0 := fun w hw => hz w (fun h => hw h.1)
  have hdom : Tendsto (fun N : ℕ => ∫ w, ‖(phaseBlock Vs N)ᶜ.indicator f w‖) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun (N : ℕ) w => ‖(phaseBlock Vs N)ᶜ.indicator f w‖) (f := fun _ => (0 : ℝ))
      (fun w => ‖f w‖)
      (fun N => ((hf.indicator (measurableSet_phaseBlock hm N).compl).norm).aestronglyMeasurable)
      hf.norm
      (fun N => ae_of_all _ fun w => by
        simp only [norm_norm]
        exact norm_indicator_le_norm_self _ _)
      (ae_of_all _ fun w => by
        by_cases hw : w ∈ phaseRegular F U
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hw)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop i] with N hN
          have : w ∈ phaseBlock Vs N := by
            exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hN, hi⟩
          show (0 : ℝ) = ‖(phaseBlock Vs N)ᶜ.indicator f w‖
          rw [indicator_of_notMem (by simpa using this)]
          simp
        · show Tendsto (fun N : ℕ => ‖(phaseBlock Vs N)ᶜ.indicator f w‖) atTop (𝓝 0)
          refine tendsto_const_nhds.congr fun N => ?_
          simp [indicator, hz w hw])
    simpa using this
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := (hdom.eventually (gt_mem_nhds (half_pos hε))).exists
  have ih := Metric.tendsto_nhds.1
    (tendsto_phase_block hU hF hm hinj hW hf N) (ε / 2) (half_pos hε)
  filter_upwards [ih] with k hk
  have hBm := measurableSet_phaseBlock hm N
  have hB : phaseBlock Vs N ⊆ phaseRegular F U := phaseBlock_subset hW N
  have i1 := integrable_phase_mul hU hF.continuousOn k (hf.indicator hBm)
    (fun w hw => indicator_of_notMem (fun h => hw (hB h).1) _)
  have i2 := integrable_phase_mul hU hF.continuousOn k (hf.indicator hBm.compl)
    (fun w hw => by
      by_cases h : w ∈ (phaseBlock Vs N)ᶜ
      · rw [indicator_of_mem h]; exact hzU w hw
      · rw [indicator_of_notMem h])
  have hsplit : (∫ w, Complex.exp (k * F w - conj (k * F w)) * f w) =
      (∫ w, Complex.exp (k * F w - conj (k * F w)) * (phaseBlock Vs N).indicator f w) +
      ∫ w, Complex.exp (k * F w - conj (k * F w)) * (phaseBlock Vs N)ᶜ.indicator f w := by
    rw [← integral_add i1 i2]
    congr 1
    funext w
    rw [← mul_add]
    congr 1
    exact (congrFun (indicator_self_add_compl (phaseBlock Vs N) f) w).symm
  have hbound : ‖∫ w, Complex.exp (k * F w - conj (k * F w)) * (phaseBlock Vs N)ᶜ.indicator f w‖
      ≤ ∫ w, ‖(phaseBlock Vs N)ᶜ.indicator f w‖ :=
    norm_integral_le_of_norm_le (hf.indicator hBm.compl).norm
      (ae_of_all _ fun w => by rw [norm_mul, norm_phase_exp, one_mul])
  rw [dist_zero_right] at hk ⊢
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hk (lt_of_le_of_lt hbound hN)
    _ = ε := add_halves ε

/-- Riemann-Lebesgue lemma for a holomorphic phase on the plane: if `F` is complex differentiable
on the open set `U`, `K ⊆ U` is compact, `f` is integrable and vanishes off `K`, and the critical
set `{w ∈ K | F' w = 0}` is null, then `∫ exp (k F - conj (k F)) f → 0` as `‖k‖ → ∞`. -/
theorem tendsto_integral_exp_holomorphic_phase {F : ℂ → ℂ} {U K : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hKU : K ⊆ U) (_hK : IsCompact K) {f : ℂ → ℂ}
    (hf : Integrable f) (hzero : ∀ w ∉ K, f w = 0)
    (hcrit : volume {w ∈ K | deriv F w = 0} = 0) :
    Tendsto (fun k : ℂ => ∫ w, Complex.exp (k * F w - conj (k * F w)) * f w)
      (cobounded ℂ) (𝓝 0) := by
  have hae : ∀ᵐ w, (phaseRegular F U).indicator f w = f w := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcrit] with w hw
    by_cases hW : w ∈ phaseRegular F U
    · simp [hW]
    · rw [indicator_of_notMem hW]
      by_contra hne
      have hK : w ∈ K := by_contra fun h => hne (hzero w h).symm
      exact hW ⟨hKU hK, fun h => hw ⟨hK, h⟩⟩
  have := tendsto_integral_phase_of_support_regular hU hF
    (hf.indicator (measurableSet_phaseRegular F hU)) (f := (phaseRegular F U).indicator f)
    (fun w hw => indicator_of_notMem hw _)
  refine this.congr fun k => ?_
  refine integral_congr_ae ?_
  filter_upwards [hae] with w hw
  rw [hw]

end PLaplaceGenus.SurfacePhase


#print axioms PLaplaceGenus.SurfacePhase.tendsto_integral_exp_holomorphic_phase
