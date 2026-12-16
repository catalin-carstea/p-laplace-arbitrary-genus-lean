import WeakNaturalGradientContinuity
import WeakNaturalGradientBeltrami
import WeightedPChartNaturalGradient

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal Topology ContDiff Distributions Gradient Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
private abbrev M := E →L[ℝ] E
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 9500000 in
/-- Interior C¹ regularity from the actual tested superquadratic
p-equation with C¹ positive definite coefficients. The regularity
and the a.e. gradient identification include critical points. -/
theorem exists_contDiffOn_one_and_weakNaturalGradient_jet_of_weak_weightedPChartFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let V := ball z (r / 32)
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict V] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict V] ∇ v ∧
      let O : Opens E := ⟨V, isOpen_ball⟩
      let F := radialGradientPower ((p - 2) / 2) ∘ ∇ v
      ∃ D : E → M, ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧
        HasWeakFDerivOn Vol O F D ∧ MemLp F 2 ((Vol).restrict V) ∧ MemLp D 2 ((Vol).restrict V) ∧
        ∀ᵐ x ∂(Vol).restrict V, ‖chartDerivativeBarZ (D x)‖ ≤
          k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (F x)‖ := by
  intro V
  let U : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
  let V' : Opens E := ⟨V, isOpen_ball⟩
  let K := closedBall z (r / 8)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKn : K.Nonempty := ⟨z, mem_closedBall_self (by linarith)⟩
  have hUK : (U : Set E) ⊆ K := ball_subset_closedBall
  have hKΩ : K ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hBall
  have hUΩ : U ≤ Ω := hUK.trans hKΩ
  have hVU : V' ≤ U := ball_subset_ball (by linarith)
  let _ : IsFiniteMeasure ((Vol).restrict (U : Set E)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  let w := W1p.restrictL hUΩ u
  let s := (p - 2) / 2
  have hs : -1 < s := by dsimp only [s]; linarith
  let N := radialGradientPower s ∘ W1p.gradient u
  let N' := radialGradientPower s ∘ W1p.gradient w
  have hW : (W1p.gradient w : E → E) =ᵐ[(Vol).restrict (U : Set E)] W1p.gradient u :=
    W1p.gradient_restrictL_ae hUΩ u
  have hNW : N =ᵐ[(Vol).restrict (U : Set E)] N' :=
    hW.symm.mono (fun x hx => congrArg (radialGradientPower s) hx)
  have hWeakU (φ : 𝓓(U, ℝ)) : (∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient w x))))) = 0 := by
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUΩ⟩
    let F := fun x => fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x))))
    have hF (x : E) (hx : x ∉ (U : Set E)) : F x = 0 := by
      unfold F
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    have h := hweak ψ
    change (∫ x in (Ω : Set E), F x) = 0 at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun hh => hx (hUΩ hh)))] at h
    refine (integral_congr_ae ?_).trans ((setIntegral_eq_integral_of_forall_compl_eq_zero hF).trans h)
    filter_upwards [hW] with x hx
    rw [hx]
  obtain ⟨D, hD, hNp, hDp⟩ := exists_weakFDerivOn_naturalGradient_of_weak_pChartFlux hp
    hA hpos u hr hBall hweak
  obtain ⟨k, d, hk, hk₁, hd, hI⟩ := ae_weak_naturalGradient_beltrami_inequality hp hK hKn hUK hKΩ
    hA hpos w hWeakU (hD.congr_ae hNW) (hNp.ae_eq hNW) hDp
  have hI' : ∀ᵐ x ∂(Vol).restrict (U : Set E),
      ‖chartDerivativeBarZ (D x)‖ ≤ k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (N x)‖ := by
    filter_upwards [hI, hNW] with x hIx hx
    rwa [hx]
  have hBU₀ : closedBall z (r / 16) ⊆ U := closedBall_subset_ball (by linarith)
  obtain ⟨N₀, hN₀, hN_eq⟩ := exists_continuous_ae_eq_of_weakNaturalGradient_beltrami
    hD hNp hDp hk hk₁ hd hI' (by linarith : 0 < r / 16) hBU₀
  have hNV : N =ᵐ[(Vol).restrict V] N₀ := by
    rw [show r / 16 / 2 = r / 32 by ring] at hN_eq
    exact hN_eq
  obtain ⟨v, hv, hvEq, hgrad⟩ := exists_contDiffOn_one_of_continuous_naturalGradient
    (hVU.trans hUΩ) u hs (N := N₀) hN₀.continuousOn hNV
  have hgrad' : (W1p.gradient u : E → E) =ᵐ[(Vol).restrict V] ∇ v := by
    filter_upwards [hNV, ae_restrict_mem (μ := Vol) (isOpen_ball.measurableSet : MeasurableSet V)]
      with x hx hxV
    rw [hgrad x hxV, ← hx]
    exact (radialGradientPower_inverse hs (W1p.gradient u x)).symm
  have hNF : N =ᵐ[(Vol).restrict V] radialGradientPower s ∘ ∇ v :=
    hgrad'.mono fun _ hx => congrArg (radialGradientPower s) hx
  have hμVU := Measure.restrict_mono_set (Vol) hVU
  refine ⟨v, hv, hvEq, hgrad', D, k, d, hk, hk₁, hd, (hD.mono hVU).congr_ae hNF,
    (hNp.mono_measure hμVU).ae_eq hNF, hDp.mono_measure hμVU, ?_⟩
  filter_upwards [ae_mono hμVU hI', hNF] with x hIx hx
  rwa [← hx]

/-- Interior C¹ chart representative of the tested superquadratic
weighted p-equation, with its actual Sobolev value and gradient. -/
theorem exists_contDiffOn_one_of_weak_weightedPChartFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let V := ball z (r / 32)
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict V] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict V] ∇ v := by
  obtain ⟨v, hv, hvEq, hgrad, _⟩ :=
    exists_contDiffOn_one_and_weakNaturalGradient_jet_of_weak_weightedPChartFlux hp hA hpos u hweak hr hBall
  exact ⟨v, hv, hvEq, hgrad⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_one_and_weakNaturalGradient_jet_of_weak_weightedPChartFlux
#print axioms PLaplaceGenus.exists_contDiffOn_one_of_weak_weightedPChartFlux
