import SurfaceChartFluxProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stokes on the closed half-plane

The divergence theorem on the closed half-plane `{z | 0 ≤ z.1}` of `ℝ × ℝ`,
where the first coordinate is the inward normal coordinate, for fields that
vanish on the closed half-plane outside a compact set.
-/

open Filter Set MeasureTheory TopologicalSpace Metric Matrix
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- **Divergence theorem on the closed half-plane.** The first coordinate is
the inward normal coordinate, so the outward normal is `(-1, 0)`. -/
theorem halfPlane_stokes (f g : ℝ × ℝ → ℝ) (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hfK : ∀ z : ℝ × ℝ, 0 ≤ z.1 → z ∉ K → f z = 0)
    (hgK : ∀ z : ℝ × ℝ, 0 ≤ z.1 → z ∉ K → g z = 0)
    (hf : ContinuousOn f {z | 0 ≤ z.1}) (hg : ContinuousOn g {z | 0 ≤ z.1})
    (hf' : ∀ z : ℝ × ℝ, 0 < z.1 → HasFDerivAt f (f' z) z)
    (hg' : ∀ z : ℝ × ℝ, 0 < z.1 → HasFDerivAt g (g' z) z)
    (hint : IntegrableOn (fun z => f' z (1, 0) + g' z (0, 1)) {z | 0 < z.1}) :
    (∫ z in {z : ℝ × ℝ | 0 < z.1}, f' z (1, 0) + g' z (0, 1)) = -∫ y : ℝ, f (0, y) := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  let H : Set (ℝ × ℝ) := {z | 0 < z.1}
  let D : ℝ × ℝ → ℝ := fun z => f' z (1, 0) + g' z (0, 1)
  let a : ℝ × ℝ := (0, -R)
  let b : ℝ × ℝ := (R, R)
  have hab : a ≤ b := ⟨hR.le, neg_le_self hR.le⟩
  have hHm : MeasurableSet H := measurableSet_lt measurable_const measurable_fst
  -- points with a coordinate of size at least `R` lie outside `K`
  have hout {z : ℝ × ℝ} (h : R ≤ |z.1| ∨ R ≤ |z.2|) : z ∉ K := by
    intro hz
    have hd := hKR hz
    rw [mem_ball, dist_zero_right, Prod.norm_def] at hd
    rcases h with h | h
    · exact absurd (lt_of_le_of_lt (le_max_left _ _) hd) (not_lt.2 (by simpa using h))
    · exact absurd (lt_of_le_of_lt (le_max_right _ _) hd) (not_lt.2 (by simpa using h))
  -- the divergence vanishes on the open half-plane outside `K`
  have hDzero {z : ℝ × ℝ} (hz : 0 < z.1) (hzK : z ∉ K) : D z = 0 := by
    have hn : (Kᶜ ∩ H) ∈ 𝓝 z :=
      inter_mem (hK.isClosed.isOpen_compl.mem_nhds hzK)
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hz)
    have hf0 : f =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.mem_of_superset hn fun w hw => hfK w (le_of_lt hw.2) hw.1
    have hg0 : g =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.mem_of_superset hn fun w hw => hgK w (le_of_lt hw.2) hw.1
    have h1 : f' z = 0 :=
      (hf' z hz).unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hf0)
    have h2 : g' z = 0 :=
      (hg' z hz).unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hg0)
    simp [D, h1, h2]
  have hIccH : Icc a b ⊆ {z : ℝ × ℝ | 0 ≤ z.1} := fun z hz => hz.1.1
  -- the normal line is null
  have hN : (volume : Measure (ℝ × ℝ)) {z | z.1 = 0} = 0 := by
    have : {z : ℝ × ℝ | z.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext z; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hae : (Icc a b : Set (ℝ × ℝ)) =ᵐ[volume] (Icc a b ∩ H : Set (ℝ × ℝ)) := by
    refine ae_eq_set.2 ⟨measure_mono_null ?_ hN, measure_mono_null ?_ measure_empty⟩
    · intro z hz
      have h0 : 0 ≤ z.1 := hz.1.1.1
      by_contra hne
      exact hz.2 ⟨hz.1, lt_of_le_of_ne h0 (Ne.symm hne)⟩
    · intro z hz
      exact absurd hz.1.1 hz.2
  have hIntIcc : IntegrableOn D (Icc a b) :=
    (hint.mono_set inter_subset_right).congr_set_ae hae
  have hmain := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g f' g' a b
    hab ∅ countable_empty (hf.mono hIccH) (hg.mono hIccH)
    (fun x hx => hf' x hx.1.1.1) (fun x hx => hg' x hx.1.1.1) hIntIcc
  have hleft : (∫ z in H, D z) = ∫ z in Icc a b, D z := by
    rw [setIntegral_congr_set hae, inter_comm]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hHm inter_subset_left ?_
    intro z hz
    apply hDzero hz.1.out
    apply hout
    by_contra hcon
    push Not at hcon
    apply hz.2
    refine ⟨hz.1, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact le_of_lt hz.1.out
    · exact (neg_le_of_abs_le hcon.2.le)
    · exact (le_abs_self _).trans hcon.1.le
    · exact (le_abs_self _).trans hcon.2.le
  have hgtop : (∫ x in a.1..b.1, g (x, b.2)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le hR.le] at hx
    exact hgK _ hx.1 (hout (Or.inr (by simp [b, abs_of_pos hR])))
  have hgbot : (∫ x in a.1..b.1, g (x, a.2)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le hR.le] at hx
    exact hgK _ hx.1 (hout (Or.inr (by simp [a, abs_of_pos hR])))
  have hfright : (∫ y in a.2..b.2, f (b.1, y)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro y _
    exact hfK _ hR.le (hout (Or.inl (by simp [b, abs_of_pos hR])))
  have hfleft : (∫ y in a.2..b.2, f (a.1, y)) = ∫ y : ℝ, f (0, y) := by
    rw [intervalIntegral.integral_of_le hab.2]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    apply hfK _ le_rfl (hout (Or.inr ?_))
    simp only [mem_Ioc, not_and_or, not_lt, not_le, a, b] at hy
    rcases hy with hy | hy
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hy.le
  change (∫ z in H, D z) = _
  rw [hleft, hmain, hgtop, hgbot, hfright, hfleft]
  ring

/-- The coordinate divergence of a covector field on the chart plane. -/
def chartDivergence (Φ : ChartPlane → Covector) (q : ChartPlane) : ℝ :=
  ∑ l : Fin 2, fderiv ℝ (fun x => Φ x l) q (EuclideanSpace.single l 1)

/-- The pairing of the coordinate gradient of `v` with a covector field. -/
def chartGradientPairing (v : ChartPlane → ℝ) (Φ : ChartPlane → Covector)
    (q : ChartPlane) : ℝ :=
  ∑ l : Fin 2, fderiv ℝ v q (EuclideanSpace.single l 1) * Φ q l

theorem chartProductCoordinates_symm_apply_zero (s t : ℝ) :
    (chartProductCoordinates.symm (s, t) : ChartPlane) 0 = s := by
  have h := chartProductCoordinates_apply (chartProductCoordinates.symm (s, t))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

theorem chartProductCoordinates_symm_apply_one (s t : ℝ) :
    (chartProductCoordinates.symm (s, t) : ChartPlane) 1 = t := by
  have h := chartProductCoordinates_apply (chartProductCoordinates.symm (s, t))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

theorem chartProductCoordinates_symm_e0 :
    (chartProductCoordinates.symm ((1 : ℝ), (0 : ℝ)) : ChartPlane) =
      EuclideanSpace.single 0 1 := by
  ext l
  fin_cases l
  · simp [chartProductCoordinates_symm_apply_zero]
  · simp [chartProductCoordinates_symm_apply_one]

theorem chartProductCoordinates_symm_e1 :
    (chartProductCoordinates.symm ((0 : ℝ), (1 : ℝ)) : ChartPlane) =
      EuclideanSpace.single 1 1 := by
  ext l
  fin_cases l
  · simp [chartProductCoordinates_symm_apply_zero]
  · simp [chartProductCoordinates_symm_apply_one]

section Cutoff

open scoped Classical

variable {U K : Set ChartPlane} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
include hU hK hKU

/-- Extension by zero outside an open set is continuous on the closed
half-plane when the function vanishes there outside a compact subset. -/
private theorem continuousOn_extendByZero {F : ChartPlane → ℝ}
    (hF : ContinuousOn F (U ∩ {q | 0 ≤ q 0}))
    (hFK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → F q = 0) :
    ContinuousOn (fun q => if q ∈ U then F q else 0) {q : ChartPlane | 0 ≤ q 0} := by
  intro q hq
  by_cases hqU : q ∈ U
  · have hev : (fun q => if q ∈ U then F q else 0) =ᶠ[𝓝[{q : ChartPlane | 0 ≤ q 0}] q] F :=
      eventually_nhdsWithin_of_eventually_nhds
        (Filter.mem_of_superset (hU.mem_nhds hqU) fun x hx => by simp [hx])
    have hc : ContinuousWithinAt F {q : ChartPlane | 0 ≤ q 0} q :=
      (hF q ⟨hqU, hq⟩).mono_of_mem_nhdsWithin
        (by rw [inter_comm]; exact inter_mem_nhdsWithin _ (hU.mem_nhds hqU))
    exact hc.congr_of_eventuallyEq hev (by simp [hqU])
  · have hqK : q ∉ K := fun h => hqU (hKU h)
    have hev : (fun q => if q ∈ U then F q else 0) =ᶠ[𝓝[{q : ChartPlane | 0 ≤ q 0}] q]
        fun _ => 0 := by
      have hn : Kᶜ ∈ 𝓝 q := hK.isClosed.isOpen_compl.mem_nhds hqK
      filter_upwards [inter_mem_nhdsWithin {q : ChartPlane | 0 ≤ q 0} hn] with x hx
      by_cases hxU : x ∈ U
      · simp [hxU, hFK x hxU hx.1 hx.2]
      · simp [hxU]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hqU])

/-- The extension by zero is differentiable on the open half-plane. -/
private theorem hasFDerivAt_extendByZero {F : ChartPlane → ℝ}
    (hFK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → F q = 0)
    (hFd : ∀ q ∈ U, 0 < q 0 → DifferentiableAt ℝ F q) {q : ChartPlane} (hq : 0 < q 0) :
    HasFDerivAt (fun q => if q ∈ U then F q else 0)
      (if q ∈ U then fderiv ℝ F q else 0) q := by
  by_cases hqU : q ∈ U
  · have hev : (fun q => if q ∈ U then F q else 0) =ᶠ[𝓝 q] F :=
      Filter.mem_of_superset (hU.mem_nhds hqU) fun x hx => by simp [hx]
    simpa [hqU] using (hFd q hqU hq).hasFDerivAt.congr_of_eventuallyEq hev
  · have hqK : q ∉ K := fun h => hqU (hKU h)
    have hev : (fun q => if q ∈ U then F q else 0) =ᶠ[𝓝 q] fun _ => 0 := by
      have hn : Kᶜ ∩ {x : ChartPlane | 0 < x 0} ∈ 𝓝 q :=
        inter_mem (hK.isClosed.isOpen_compl.mem_nhds hqK)
          ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hq)
      filter_upwards [hn] with x hx
      by_cases hxU : x ∈ U
      · simp [hxU, hFK x hxU (le_of_lt hx.2) hx.1]
      · simp [hxU]
    simpa [hqU] using (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hev

/-- **Green identity in one half-ball chart.** Let `U` be open in the chart
plane, and let `v` vanish on the closed half-plane part of `U` outside a
compact `K ⊆ U`. The first coordinate is the inward normal coordinate of
`chartProductCoordinates`; with outward normal `-e₀`, Stokes gives
`∫ ⟨∇v, Φ⟩ + v div Φ = -∫ v Φ₀` over the flat face. -/
theorem chartHalfBall_green (v : ChartPlane → ℝ) (Φ : ChartPlane → Covector)
    (hvK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → v q = 0)
    (hv : ContinuousOn v (U ∩ {q | 0 ≤ q 0})) (hΦ : ContinuousOn Φ (U ∩ {q | 0 ≤ q 0}))
    (hvd : ∀ q ∈ U, 0 < q 0 → DifferentiableAt ℝ v q)
    (hΦd : ∀ q ∈ U, 0 < q 0 → ∀ l, DifferentiableAt ℝ (fun x => Φ x l) q)
    (hint : IntegrableOn (fun q => chartGradientPairing v Φ q + v q * chartDivergence Φ q)
      (U ∩ {q | 0 < q 0})) :
    (∫ q in U ∩ {q | 0 < q 0}, chartGradientPairing v Φ q + v q * chartDivergence Φ q) =
      -∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ U},
        v (chartProductCoordinates.symm (0, y)) * Φ (chartProductCoordinates.symm (0, y)) 0 := by
  let e := chartProductCoordinates
  let F (l : Fin 2) (q : ChartPlane) : ℝ := v q * Φ q l
  let G (l : Fin 2) (q : ChartPlane) : ℝ := if q ∈ U then F l q else 0
  let G' (l : Fin 2) (q : ChartPlane) : ChartPlane →L[ℝ] ℝ := if q ∈ U then fderiv ℝ (F l) q else 0
  let h (q : ChartPlane) : ℝ := chartGradientPairing v Φ q + v q * chartDivergence Φ q
  have he0 (z : ℝ × ℝ) : (e.symm z : ChartPlane) 0 = z.1 :=
    chartProductCoordinates_symm_apply_zero z.1 z.2
  have hFK (l : Fin 2) : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → F l q = 0 := fun q hq h0 hqK => by
    simp [F, hvK q hq h0 hqK]
  have hFc (l : Fin 2) : ContinuousOn (F l) (U ∩ {q | 0 ≤ q 0}) :=
    hv.mul ((continuous_apply l).comp_continuousOn hΦ)
  have hFd (l : Fin 2) : ∀ q ∈ U, 0 < q 0 → DifferentiableAt ℝ (F l) q := fun q hq h0 =>
    (hvd q hq h0).mul (hΦd q hq h0 l)
  have hGc (l : Fin 2) := continuousOn_extendByZero hU hK hKU (hFc l) (hFK l)
  have hGd (l : Fin 2) {q : ChartPlane} (hq : 0 < q 0) :=
    hasFDerivAt_extendByZero hU hK hKU (hFK l) (hFd l) hq
  have hmaps : MapsTo e.symm {z : ℝ × ℝ | 0 ≤ z.1} {q : ChartPlane | 0 ≤ q 0} :=
    fun z hz => by simpa [he0] using hz
  have hpre : (e.symm ⁻¹' {q : ChartPlane | 0 < q 0}) = {z : ℝ × ℝ | 0 < z.1} := by
    ext z; simp [he0]
  have hmp : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv
      measurePreserving_chartProductCoordinates
  have hme : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have hUm : MeasurableSet U := hU.measurableSet
  -- the divergence of the extended field
  let D (z : ℝ × ℝ) : ℝ := (G' 0 (e.symm z)).comp (e.symm : ℝ × ℝ →L[ℝ] ChartPlane) (1, 0) +
    (G' 1 (e.symm z)).comp (e.symm : ℝ × ℝ →L[ℝ] ChartPlane) (0, 1)
  have hD (z : ℝ × ℝ) (hz : 0 < z.1) : D z = U.indicator h (e.symm z) := by
    have hq : 0 < (e.symm z : ChartPlane) 0 := by simpa [he0] using hz
    simp only [D, ContinuousLinearMap.comp_apply]
    rw [show ((e.symm : ℝ × ℝ →L[ℝ] ChartPlane) ((1 : ℝ), (0 : ℝ))) =
        EuclideanSpace.single 0 1 from chartProductCoordinates_symm_e0,
      show ((e.symm : ℝ × ℝ →L[ℝ] ChartPlane) ((0 : ℝ), (1 : ℝ))) =
        EuclideanSpace.single 1 1 from chartProductCoordinates_symm_e1]
    generalize e.symm z = q at hq ⊢
    by_cases hqU : q ∈ U
    · have hm (l : Fin 2) : fderiv ℝ (F l) q =
          v q • fderiv ℝ (fun x => Φ x l) q + Φ q l • fderiv ℝ v q :=
        fderiv_mul (hvd q hqU hq) (hΦd q hqU hq l)
      simp only [G', hqU, ite_true, indicator_of_mem hqU, hm, h, chartGradientPairing,
        chartDivergence, Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul]
      ring
    · simp [G', hqU]
  have hDae : EqOn D (fun z => U.indicator h (e.symm z)) {z : ℝ × ℝ | 0 < z.1} :=
    fun z hz => hD z hz
  have hHm : MeasurableSet {z : ℝ × ℝ | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
  have hintH : IntegrableOn (fun z => U.indicator h (e.symm z)) {z : ℝ × ℝ | 0 < z.1} := by
    rw [← hpre]
    have hI : IntegrableOn (U.indicator h) {q : ChartPlane | 0 < q 0} := by
      rw [IntegrableOn, integrable_indicator_iff hUm, IntegrableOn,
        Measure.restrict_restrict hUm]
      exact hint
    exact (hmp.integrableOn_comp_preimage hme).2 hI
  have hstokes := halfPlane_stokes (G 0 ∘ e.symm) (G 1 ∘ e.symm)
    (fun z => (G' 0 (e.symm z)).comp (e.symm : ℝ × ℝ →L[ℝ] ChartPlane))
    (fun z => (G' 1 (e.symm z)).comp (e.symm : ℝ × ℝ →L[ℝ] ChartPlane))
    (hK.image e.continuous)
    (fun z hz hzK => by
      have hzK' : e.symm z ∉ K := fun hk => hzK ⟨_, hk, e.apply_symm_apply z⟩
      by_cases hU' : e.symm z ∈ U
      · simp [G, hU', hFK 0 _ hU' (by simpa [he0] using hz) hzK']
      · simp [G, hU'])
    (fun z hz hzK => by
      have hzK' : e.symm z ∉ K := fun hk => hzK ⟨_, hk, e.apply_symm_apply z⟩
      by_cases hU' : e.symm z ∈ U
      · simp [G, hU', hFK 1 _ hU' (by simpa [he0] using hz) hzK']
      · simp [G, hU'])
    ((hGc 0).comp e.symm.continuous.continuousOn hmaps)
    ((hGc 1).comp e.symm.continuous.continuousOn hmaps)
    (fun z hz => (hGd 0 (by simpa [he0] using hz)).comp z e.symm.hasFDerivAt)
    (fun z hz => (hGd 1 (by simpa [he0] using hz)).comp z e.symm.hasFDerivAt)
    (hintH.congr_fun hDae.symm hHm)
  change (∫ z in {z : ℝ × ℝ | 0 < z.1}, D z) = _ at hstokes
  rw [setIntegral_congr_fun hHm hDae, ← hpre,
    hmp.setIntegral_preimage_emb hme, setIntegral_indicator hUm, inter_comm] at hstokes
  rw [hstokes]
  congr 1
  have hS : MeasurableSet {y : ℝ | e.symm (0, y) ∈ U} :=
    (hU.preimage (e.symm.continuous.comp (continuous_const.prodMk continuous_id))).measurableSet
  rw [← integral_indicator hS]
  rfl

/-- Green identity in one half-ball chart, with the gradient of `v` given
by a covector field `gv` on the open half-ball. -/
theorem chartHalfBall_green_of_gradient (v : ChartPlane → ℝ) (Φ gv : ChartPlane → Covector)
    (hvK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → v q = 0)
    (hv : ContinuousOn v (U ∩ {q | 0 ≤ q 0})) (hΦ : ContinuousOn Φ (U ∩ {q | 0 ≤ q 0}))
    (hvd : ∀ q ∈ U, 0 < q 0 → DifferentiableAt ℝ v q)
    (hΦd : ∀ q ∈ U, 0 < q 0 → ∀ l, DifferentiableAt ℝ (fun x => Φ x l) q)
    (hgv : ∀ q ∈ U, 0 < q 0 → ∀ l, fderiv ℝ v q (EuclideanSpace.single l 1) = gv q l)
    (hint₁ : IntegrableOn (fun q => gv q ⬝ᵥ Φ q) (U ∩ {q | 0 < q 0}))
    (hint₂ : IntegrableOn (fun q => v q * chartDivergence Φ q) (U ∩ {q | 0 < q 0})) :
    (∫ q in U ∩ {q | 0 < q 0}, gv q ⬝ᵥ Φ q) +
        (∫ q in U ∩ {q | 0 < q 0}, v q * chartDivergence Φ q) =
      -∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ U},
        v (chartProductCoordinates.symm (0, y)) * Φ (chartProductCoordinates.symm (0, y)) 0 := by
  have hUH : MeasurableSet (U ∩ {q : ChartPlane | 0 < q 0}) :=
    hU.measurableSet.inter (measurableSet_lt measurable_const
      (PiLp.continuous_apply 2 _ 0).measurable)
  have heq : EqOn (fun q => chartGradientPairing v Φ q + v q * chartDivergence Φ q)
      (fun q => gv q ⬝ᵥ Φ q + v q * chartDivergence Φ q) (U ∩ {q | 0 < q 0}) := by
    intro q hq
    simp only [chartGradientPairing, dotProduct, hgv q hq.1 hq.2]
  rw [← integral_add hint₁ hint₂, ← setIntegral_congr_fun hUH heq]
  exact chartHalfBall_green hU hK hKU v Φ hvK hv hΦ hvd hΦd
    ((hint₁.add hint₂).congr_fun heq.symm hUH)

/-- **Deliverable form (matrix field).** For a matrix field `A` and the
gradient field `gu` of `u`, with `v` vanishing near the curved part:
`∫ ⟨∇v, A∇u⟩ + ∫ v div(A∇u) = -∫ v (A∇u)₀` over the flat face, where the
first coordinate of `chartProductCoordinates` is the inward normal. -/
theorem chartHalfBall_green_matrix (A : ChartPlane → Mat₂) (v : ChartPlane → ℝ)
    (gu gv : ChartPlane → Covector)
    (hvK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → v q = 0)
    (hv : ContinuousOn v (U ∩ {q | 0 ≤ q 0}))
    (hA : ContinuousOn A (U ∩ {q | 0 ≤ q 0})) (hgu : ContinuousOn gu (U ∩ {q | 0 ≤ q 0}))
    (hvd : ∀ q ∈ U, 0 < q 0 → DifferentiableAt ℝ v q)
    (hAd : ∀ q ∈ U, 0 < q 0 → ∀ l, DifferentiableAt ℝ (fun x => (A x *ᵥ gu x) l) q)
    (hgv : ∀ q ∈ U, 0 < q 0 → ∀ l, fderiv ℝ v q (EuclideanSpace.single l 1) = gv q l)
    (hint₁ : IntegrableOn (fun q => gv q ⬝ᵥ A q *ᵥ gu q) (U ∩ {q | 0 < q 0}))
    (hint₂ : IntegrableOn (fun q => v q * chartDivergence (fun x => A x *ᵥ gu x) q)
      (U ∩ {q | 0 < q 0})) :
    (∫ q in U ∩ {q | 0 < q 0}, gv q ⬝ᵥ A q *ᵥ gu q) +
        (∫ q in U ∩ {q | 0 < q 0}, v q * chartDivergence (fun x => A x *ᵥ gu x) q) =
      -∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ U},
        v (chartProductCoordinates.symm (0, y)) *
          (A (chartProductCoordinates.symm (0, y)) *ᵥ gu (chartProductCoordinates.symm (0, y))) 0 := by
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have h2 : ContinuousOn (fun x => (A x, gu x)) (U ∩ {q | 0 ≤ q 0}) := hA.prodMk hgu
  have hΦ := hm.comp_continuousOn h2
  exact chartHalfBall_green_of_gradient hU hK hKU v (fun x => A x *ᵥ gu x) gv hvK hv hΦ
    hvd hAd hgv hint₁ hint₂

end Cutoff

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlane_stokes
#print axioms PLaplaceGenus.chartHalfBall_green
#print axioms PLaplaceGenus.chartHalfBall_green_of_gradient
#print axioms PLaplaceGenus.chartHalfBall_green_matrix
