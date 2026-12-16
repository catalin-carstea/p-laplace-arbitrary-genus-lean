import WeakFluxMollification
import PChartSmoothStream
import PlanarSobolevGradientRange
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal NNReal Topology ContDiff Distributions Convolution Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 7500000 in
/-- A planar Lp weak divergence-free current has a W¹p conjugate
potential on smaller interior disks. The gradient is its
counterclockwise rotation. -/
theorem exists_W1p_gradient_quarterTurn_of_weakFlux
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {Ω : Opens E} {J : E → E} (hJ : MemLp J p ((Vol).restrict (Ω : Set E)))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hΩ : closedBall z r ⊆ Ω) :
    let U : Opens E := ⟨ball z (r / 4), isOpen_ball⟩
    ∃ v : W1p Vol U p, (W1p.gradient v : E → E) =ᵐ[(Vol).restrict (U : Set E)]
      fun x => weakChartQuarterTurn (J x) := by
  intro U
  let B : Opens E := ⟨ball z r, isOpen_ball⟩
  let W : Opens E := ⟨ball z (r / 2), isOpen_ball⟩
  let K := closedBall z (r / 4)
  let ν := (Vol).restrict (U : Set E)
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hΩ
  have hUB : U ≤ B := ball_subset_ball (by linarith)
  have hKU : (U : Set E) ⊆ K := ball_subset_closedBall
  have hWK : K ⊆ W := closedBall_subset_ball (by linarith)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
    ((measure_mono hKU).trans_lt (isCompact_closedBall z (r / 4)).measure_lt_top).ne
  let _ := hν
  let J₀ := (B : Set E).indicator J
  have hJ₀ : MemLp J₀ p Vol := (memLp_indicator_iff_restrict B.isOpen.measurableSet.nullMeasurableSet).2
    (hJ.mono_measure (Measure.restrict_mono_set _ hBΩ))
  have hFlux (φ : 𝓓(B, ℝ)) : (∫ x in (B : Set E), fderiv ℝ (φ : E → ℝ) x (J₀ x)) = 0 := by
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBΩ⟩
    have hVan (x : E) (hx : x ∉ (B : Set E)) : fderiv ℝ (φ : E → ℝ) x (J x) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    have h := hweak ψ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
    · refine (integral_congr_ae ?_).trans ((setIntegral_eq_integral_of_forall_compl_eq_zero hVan).trans h)
      filter_upwards [ae_restrict_mem (μ := Vol) B.isOpen.measurableSet] with x hx
      rw [show J₀ x = J x from indicator_of_mem hx _]
    · exact fun x hx => hVan x (fun h => hx (hBΩ h))
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (show 0 < r / 4 by linarith)
  have hφ (n : ℕ) : (φ n).rOut ≤ r / 4 := by
    dsimp only [φ, ContDiffBump.rOut_shrinking]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hφ₀ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (by linarith : 0 < r / 4)
  let conv := fun n => (φ n).normed Vol ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Vol] J₀
  have hconv (n : ℕ) : ContDiff ℝ 1 (conv n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _
      (φ n).contDiff_normed (hJ₀.locallyIntegrable Fact.out)
  have hDiv (n : ℕ) (x : E) (hx : x ∈ W) :
      (∑ i, ⟪e i, fderiv ℝ (conv n) x (e i)⟫_ℝ) = 0 := by
    have hInside : closedBall x (φ n).rOut ⊆ B := by
      intro y hy
      change y ∈ ball z r
      have h₁ := mem_closedBall.1 hy
      have h₂ := mem_ball.1 (show x ∈ ball z (r / 2) from hx)
      exact mem_ball.2 ((dist_triangle y x z).trans_lt (by linarith [hφ n]))
    exact mollified_weakFlux_divergence_eq_zero e (hJ₀.locallyIntegrable Fact.out) hFlux
      (φ n).contDiff_normed (by rw [(φ n).tsupport_normed_eq]) hInside
  choose g hg using fun n => exists_hasFDerivAt_stream_of_differentiable_divergence_zero
    W.isOpen (convex_ball z (r / 2)) ((hconv n).differentiable one_ne_zero).differentiableOn (hDiv n)
  have hgC (n : ℕ) : ContDiffOn ℝ 1 (g n) W := by
    have hEq : Set.EqOn (fderiv ℝ (g n)) (fun x => innerSL ℝ (weakChartQuarterTurn (conv n x))) W :=
      fun x hx => (hg n x hx).fderiv
    have hGC : ContinuousOn (fderiv ℝ (g n)) W :=
      ((innerSL ℝ).continuous.comp (weakChartQuarterTurn.continuous.comp (hconv n).continuous)).continuousOn.congr hEq
    rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen W.isOpen]
    exact ⟨fun x hx => (hg n x hx).differentiableAt.differentiableWithinAt,
      (by simp), contDiffOn_zero.2 hGC⟩
  have hUgrad (n : ℕ) : ∃ u : W1p Vol U p, (W1p.gradient u : E → E) =ᵐ[ν]
      fun x => weakChartQuarterTurn (conv n x) := by
    obtain ⟨u, _, hG⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (p := p) (mu := Vol)
      W.isOpen (hgC n) (isCompact_closedBall z (r / 4)) hKU hWK
    refine ⟨u, hG.trans ?_⟩
    filter_upwards [ae_restrict_mem (μ := Vol) U.isOpen.measurableSet] with x hx
    exact hasGradientAt_iff_hasFDerivAt.2 (hg n x (hWK (hKU hx))) |>.gradient
  choose u hUgrad using hUgrad
  let P : Lp E p Vol →L[ℝ] Lp E p ν := (Lp.LpToLpOfMeasureLeSMul (p := p) (E := E) (c := 1)
    (μ := ν) (ν := Vol) (by simp) (by simpa only [one_smul] using Measure.restrict_le_self))
  let Q := (weakChartQuarterTurn.compLpL (p := p) (μ := ν)).comp P
  let A := hJ₀.toLp J₀
  let Aₙ := fun n => normedBumpLp (p := p) hp (φ n) Vol A
  have hAA : Tendsto Aₙ atTop (𝓝 A) := tendsto_normedBumpLp hp hφ₀ _
  have hQread (f : Lp E p Vol) : (Q f : E → E) =ᵐ[ν] fun x => weakChartQuarterTurn (f x) := by
    change ((weakChartQuarterTurn.compLpL p ν (P f) : Lp E p ν) : E → E) =ᵐ[ν] _
    exact (weakChartQuarterTurn.coeFn_compLpL (P f)).trans
      ((Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
        (by simpa only [one_smul] using (Measure.restrict_le_self : ν ≤ Vol)) f).mono
        fun x hx => congrArg weakChartQuarterTurn hx)
  have hGradLaw (n : ℕ) : W1p.gradient (u n) = Q (Aₙ n) := by
    apply Lp.ext
    have hconvAe : (Aₙ n : E → E) =ᵐ[Vol] conv n :=
      normedBumpLp_ae_eq_convolution hp (φ n) hJ₀
    exact (hUgrad n).trans ((hQread (Aₙ n)).trans
      ((ae_restrict_of_ae hconvAe).mono fun _ hx => congrArg weakChartQuarterTurn hx)).symm
  have hG : Tendsto (fun n => W1p.gradient (u n)) atTop (𝓝 (Q A)) := by
    simp_rw [hGradLaw]
    exact Q.continuous.continuousAt.tendsto.comp hAA
  obtain ⟨v, hv⟩ := exists_W1p_gradient_eq_of_tendsto_gradients hp
    (convex_ball z (r / 4)) (isBounded_ball) (U.isOpen.measure_ne_zero Vol
      ⟨z, mem_ball_self (by linarith)⟩) hG
  refine ⟨v, ?_⟩
  rw [hv]
  refine (hQread A).trans ?_
  filter_upwards [ae_restrict_of_ae hJ₀.coeFn_toLp,
    ae_restrict_mem (μ := Vol) U.isOpen.measurableSet] with x hx hxU
  rw [show A x = J₀ x from hx, show J₀ x = J x from indicator_of_mem (hUB hxU) _]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_W1p_gradient_quarterTurn_of_weakFlux
