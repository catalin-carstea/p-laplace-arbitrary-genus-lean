import HalfSpaceTraceStrongSlices
import StrongSliceTangentialDerivative
import NaturalGradientInverseLp
import BoundaryNaturalTraceGraphParameter

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal ContDiff Topology Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
private abbrev H := normalHalfSpace (E := ℝ) 0
local notation "Vol" => (volume : Measure F)
local notation "ν" => (volume : Measure ℝ)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 8500000 in
/-- The actual Sobolev trace of the natural gradient lies on the trace graph
given by the derivative of the smooth Dirichlet value. The hypotheses use
only interior representatives and ordinary Sobolev traces. -/
theorem halfSpace_naturalGradient_trace_graph
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {O : Opens ℝ} {r : ℝ} (hr : 0 < r)
    (u : W1p Vol H (ENNReal.ofReal p))
    (n₀ n₁ : W1p Vol H 2)
    {v : F → ℝ} (hv : ContDiffOn ℝ 1 v H)
    (hval : (W1p.value u : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] v)
    {N : F → F} (hN : ContinuousOn N H)
    (hN₀ : (W1p.value n₀ : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] fun x => (N x).fst)
    (hN₁ : (W1p.value n₁ : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] fun x => (N x).snd)
    (hActual : ∀ t ∈ Ioo (0 : ℝ) r, ∀ y ∈ O,
      N (WithLp.toLp 2 (t, y)) = radialGradientPower ((p - 2) / 2) (∇ v (WithLp.toLp 2 (t, y))))
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g O)
    (htrace : (W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 u : ℝ → ℝ) =ᵐ[(ν).restrict (O : Set ℝ)] g) :
    let hs : 0 ≤ (p - 2) / 2 := by linarith
    ∀ᵐ y ∂(ν).restrict (O : Set ℝ),
      W1p.halfSpaceTrace (by simp : (2 : ℝ≥0∞) ≠ ⊤) 0 n₁ y =
        naturalTraceGraph hs (deriv g y)
          (W1p.halfSpaceTrace (by simp : (2 : ℝ≥0∞) ≠ ⊤) 0 n₀ y) := by
  intro hs
  let P := ENNReal.ofReal p
  let q := ENNReal.ofReal (p / (p - 1))
  have hqc := (Real.HolderConjugate.conjExponent (show 1 < p by linarith)).symm
  let _ : q.HolderConjugate P := hqc.ennrealOfReal
  let _ : Fact (1 ≤ q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hqc.lt.le⟩
  let h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  let b₀ := W1p.halfSpaceTrace h2 0 n₀
  let b₁ := W1p.halfSpaceTrace h2 0 n₁
  obtain ⟨U, hU, hUs⟩ := exists_halfSpaceTrace_strong_normal_slices ENNReal.ofReal_ne_top u hv.continuousOn hval
  obtain ⟨S₀, hS₀, hS₀s⟩ := exists_halfSpaceTrace_strong_normal_slices h2 n₀
    ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp_continuousOn hN) hN₀
  obtain ⟨S₁, hS₁, hS₁s⟩ := exists_halfSpaceTrace_strong_normal_slices h2 n₁
    ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp_continuousOn hN) hN₁
  let j₀ : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (1, 0))
  let j₁ : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (0, 1))
  let S (t : ℝ) := j₀.compLpL 2 ν (S₀ t) + j₁.compLpL 2 ν (S₁ t)
  let Sbar := j₀.compLpL 2 ν b₀ + j₁.compLpL 2 ν b₁
  have hS : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 Sbar) :=
    (((j₀.compLpL 2 ν).continuous.tendsto b₀).comp hS₀).add
      (((j₁.compLpL 2 ν).continuous.tendsto b₁).comp hS₁)
  have hj (a b : ℝ) : j₀ a + j₁ b = WithLp.toLp 2 (a, b) := by
    change a • (WithLp.toLp 2 (1, 0) : F) + b • WithLp.toLp 2 (0, 1) = _
    rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    simp
  have hSread (t : ℝ) (ht : 0 < t) : (S t : ℝ → F) =ᵐ[ν] fun y => N (WithLp.toLp 2 (t, y)) := by
    filter_upwards [Lp.coeFn_add (j₀.compLpL 2 ν (S₀ t)) (j₁.compLpL 2 ν (S₁ t)),
      j₀.coeFn_compLpL (S₀ t), j₁.coeFn_compLpL (S₁ t), hS₀s t ht, hS₁s t ht] with y hy h₀ h₁ h₂ h₃
    rw [show S t y = _ from hy, Pi.add_apply, h₀, h₁, h₂, h₃, hj]
    rfl
  have hSbarRead : (Sbar : ℝ → F) =ᵐ[ν] fun y => WithLp.toLp 2 (b₀ y, b₁ y) := by
    filter_upwards [Lp.coeFn_add (j₀.compLpL 2 ν b₀) (j₁.compLpL 2 ν b₁),
      j₀.coeFn_compLpL b₀, j₁.coeFn_compLpL b₁] with y hy h₀ h₁
    rw [show Sbar y = _ from hy, Pi.add_apply, h₀, h₁, hj]
  let Inv (X : Lp F 2 ν) := (memLp_inverseNaturalPower hp (Lp.memLp X)).toLp (inverseNaturalPower p ∘ X)
  let Pr := (WithLp.sndL 2 ℝ ℝ ℝ).compLpL P ν
  let T (t : ℝ) := Pr (Inv (S t))
  let Tbar := Pr (Inv Sbar)
  have hInv (X : Lp F 2 ν) : (Pr (Inv X) : ℝ → ℝ) =ᵐ[ν] fun y => (inverseNaturalPower p (X y)).snd := by
    filter_upwards [(WithLp.sndL 2 ℝ ℝ ℝ).coeFn_compLpL (Inv X),
      (memLp_inverseNaturalPower hp (Lp.memLp X)).coeFn_toLp] with y hy hX
    rw [hy, show Inv X y = _ from hX]
    rfl
  have hT : Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 Tbar) :=
    (Pr.continuous.tendsto (Inv Sbar)).comp (tendsto_inverseNaturalPower_Lp hp hS)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t h₀ h₁
    exact ⟨h₀, h₁⟩
  have hDiff : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasWeakLineDerivOn ν O (U t : ℝ → ℝ) (T t : ℝ → ℝ) 1 := by
    filter_upwards [hsmall] with t ht
    let vₜ := fun y => v (WithLp.toLp 2 (t, y))
    let wₜ := fun y => (∇ v (WithLp.toLp 2 (t, y))).snd
    have hVt : (U t : ℝ → ℝ) =ᵐ[(ν).restrict (O : Set ℝ)] vₜ :=
      (hUs t ht.1).filter_mono (ae_mono Measure.restrict_le_self)
    have hWt : (T t : ℝ → ℝ) =ᵐ[(ν).restrict (O : Set ℝ)] wₜ := by
      filter_upwards [(hInv (S t)).filter_mono (ae_mono Measure.restrict_le_self),
        (hSread t ht.1).filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (μ := ν) O.isOpen.measurableSet] with y hy hyN hyO
      rw [hy, hyN, hActual t ht y hyO]
      change (radialGradientPower ((((p - 2) / 2) + 1)⁻¹ - 1)
        (radialGradientPower ((p - 2) / 2) (∇ v (WithLp.toLp 2 (t, y))))).snd = _
      rw [radialGradientPower_inverse (by linarith : -1 < (p - 2) / 2)]
    have hVloc : LocallyIntegrableOn vₜ O ν :=
      LocallyIntegrableOn.congr hVt
        (((Lp.memLp (U t)).locallyIntegrable (show 1 ≤ P from Fact.out)).locallyIntegrableOn O)
    have hWloc : LocallyIntegrableOn wₜ O ν :=
      LocallyIntegrableOn.congr hWt
        (((Lp.memLp (T t)).locallyIntegrable (show 1 ≤ P from Fact.out)).locallyIntegrableOn O)
    have hwLine : HasWeakLineDerivOn ν O vₜ wₜ 1 := by
      apply hasWeakLineDerivOn_of_hasLineDerivAt hVloc hWloc
      intro y hy
      have hd : DifferentiableAt ℝ v (WithLp.toLp 2 (t, y)) :=
        (hv.contDiffAt ((normalHalfSpace (E := ℝ) 0).isOpen.mem_nhds ht.1)).differentiableAt one_ne_zero
      let j : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (0, 1))
      have hcurve : HasDerivAt (fun z : ℝ => WithLp.toLp 2 (t, z)) (WithLp.toLp 2 (0, 1)) y := by
        convert (j.hasDerivAt).const_add (WithLp.toLp 2 (t, 0)) using 1
        · funext z
          rw [← hj t z]
          have ht0 : j₀ t = WithLp.toLp 2 (t, 0) := by
            change t • (WithLp.toLp 2 (1, 0) : F) = _
            rw [← WithLp.toLp_smul]
            simp
          rw [ht0]
        · change WithLp.toLp 2 (0, 1) = (1 : ℝ) • (WithLp.toLp 2 (0, 1) : F)
          rw [one_smul]
      have hc := hd.hasFDerivAt.comp_hasDerivAt y hcurve
      have he : fderiv ℝ v (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (0, 1)) = wₜ y := by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
        change ⟪∇ v (WithLp.toLp 2 (t, y)), WithLp.toLp 2 (0, 1)⟫_ℝ = _
        rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
        change (∇ v (WithLp.toLp 2 (t, y))).fst * 0 +
          (∇ v (WithLp.toLp 2 (t, y))).snd * 1 = wₜ y
        simp only [mul_zero, zero_add, mul_one, wₜ]
      rw [he] at hc
      have hh := hc.hasFDerivAt.hasLineDerivAt (1 : ℝ)
      rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hh
      exact hh
    exact (hwLine.congr_ae hVt.symm).congr_ae_deriv hWt.symm
  have hweak := hasWeakLineDerivOn_of_tendsto_Lp_slices (q := q) (show 1 ≤ P from Fact.out) hU hT hDiff
  have hweak' := hweak.congr_ae htrace
  have hCl : HasWeakLineDerivOn ν O g (fun y => fderiv ℝ g y 1) 1 :=
    (hg.hasWeakFDerivOn_fderiv).hasWeakLineDerivOn 1
  have hFinal := hweak'.ae_eq hCl
  filter_upwards [hFinal, (hInv Sbar).filter_mono (ae_mono Measure.restrict_le_self),
    hSbarRead.filter_mono (ae_mono Measure.restrict_le_self)] with y hy hy₀ hyS
  rw [hy₀, hyS] at hy
  have hdy : fderiv ℝ g y 1 = deriv g y := fderiv_apply_one_eq_deriv
  rw [hdy] at hy
  exact (naturalTraceGraph_eq_snd_of_inverse_snd hs (WithLp.toLp 2 (b₀ y, b₁ y)) hy).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.halfSpace_naturalGradient_trace_graph
