import ComplexLoopWindingRules
import NormalizedHomeomorphWinding
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

open Filter Set Function TopologicalSpace Metric unitInterval Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

private theorem continuous_circle_restriction {U : Set ℂ} {C : ℂ → ℂ} (hC : ContinuousOn C U)
    {x : ℂ} {r : ℝ} (h : MapsTo (planarCirclePath x r) univ U) :
    Continuous fun t => C (planarCirclePath x r t) :=
  continuousOn_univ.1 (hC.comp (planarCirclePath x r).continuous.continuousOn h)

/-- A critical zero of the conjugated gradient representation has
strictly negative winding for the ordinary gradient. The gauged
holomorphic factor determines the positive multiplicity, and the
normalized planar homeomorphism preserves the orientation. -/
theorem exists_isolated_zero_negative_winding_of_Stoilow
    {U : Set ℂ} (hU : IsOpen U) {F S : ℂ → ℂ} (hS : Continuous S)
    (E : ℂ ≃ₜ ℂ)
    (hInf : Tendsto (fun z => E z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (hHol : DifferentiableOn ℂ ((fun z => Complex.exp (-S z) * F z) ∘ E.symm) (E.symm ⁻¹' U))
    {x : ℂ} (hx : x ∈ U) (hFx : F x = 0)
    (hnz : ¬ ∀ᶠ z in 𝓝 x, F z = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ r > 0, closedBall x r ⊆ U ∧
      (∀ z ∈ closedBall x r, F z = 0 ↔ z = x) ∧
      ∀ s > 0, s ≤ r → ∃ f : C(I, ℂ),
        (∀ t, f t = conj (F (planarCirclePath x s t))) ∧
        ∃ hp : f 0 = f 1, ∃ h₀ : ∀ t, f t ≠ 0, complexLoopWinding f hp h₀ = -(m : ℤ) := by
  let G := fun z => Complex.exp (-S z) * F z
  let H := G ∘ E.symm
  have hW : IsOpen (E.symm ⁻¹' U) := hU.preimage E.symm.continuous
  have hEx : E x ∈ E.symm ⁻¹' U := by simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hx
  have hA : AnalyticAt ℂ H (E x) := hHol.analyticAt (hW.mem_nhds hEx)
  have hNonzero : ¬ ∀ᶠ z in 𝓝 (E x), H z = 0 := by
    intro h
    apply hnz
    filter_upwards [E.continuous.continuousAt.tendsto.eventually h] with z hz
    have he : H (E z) = G z := by simp only [H, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨m, g, hg, hg₀, hRep⟩ := hA.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hNonzero
  let d := fun z => Complex.exp (S z) * g (E z)
  have hd₀ : d x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hg₀
  have hdc (z : ℂ) (hz : ContinuousAt g (E z)) : ContinuousAt d z :=
    (Complex.continuous_exp.comp hS).continuousAt.mul (hz.comp E.continuous.continuousAt)
  have hDecomp : ∀ᶠ z in 𝓝 x, F z = (E z - E x)^m * d z := by
    filter_upwards [E.continuous.continuousAt.tendsto.eventually hRep] with z hz
    have hH : H (E z) = G z := by simp only [H, Function.comp_apply, Homeomorph.symm_apply_apply]
    have he := congrArg (Complex.exp (S z) * ·) (hH.symm.trans hz)
    change Complex.exp (S z) * (Complex.exp (-S z) * F z) =
      Complex.exp (S z) * ((E z - E x)^m * g (E z)) at he
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at he
    simpa only [d, mul_left_comm] using he
  have hmp : 0 < m := by
    by_contra! hm
    have hh := hDecomp.self_of_nhds
    rw [Nat.eq_zero_of_le_zero hm, pow_zero, one_mul, hFx] at hh
    exact hd₀ hh.symm
  have hClose : ∀ᶠ z in 𝓝 x, ‖d z - d x‖ < ‖d x‖ := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hdc x hg.continuousAt) _ (norm_pos_iff.mpr hd₀)
  have hCnear : ∀ᶠ z in 𝓝 x, ContinuousAt d z :=
    (E.continuous.continuousAt.tendsto.eventually hg.eventually_continuousAt).mono fun _ hz => hdc _ hz
  have hall : ∀ᶠ z in 𝓝 x,
      z ∈ U ∧ F z = (E z - E x)^m * d z ∧ ‖d z - d x‖ < ‖d x‖ ∧ ContinuousAt d z := by
    filter_upwards [hU.mem_nhds hx, hDecomp, hClose, hCnear] with z hz hF hC hc
    exact ⟨hz, hF, hC, hc⟩
  obtain ⟨r, hr, hrA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hall
  have hU' : closedBall x r ⊆ U := fun _ hz => (hrA hz).1
  have hd' (z : ℂ) (hz : z ∈ closedBall x r) : d z ≠ 0 := by
    intro h
    have hh := (hrA hz).2.2.1
    rw [h, zero_sub, norm_neg] at hh
    exact (lt_irrefl _ hh)
  refine ⟨m, hmp, r, hr, hU', ?_, ?_⟩
  · intro z hz
    constructor
    · intro hF
      have hh := (hrA hz).2.1
      rw [hF, eq_comm, mul_eq_zero] at hh
      apply E.injective
      by_contra hne
      exact pow_ne_zero m (sub_ne_zero.mpr hne) (hh.resolve_right (hd' z hz))
    · intro h
      rwa [h]
  · intro s hs hsr
    let f := centeredHomeomorphCircle E x s
    have hf : f 0 = f 1 := centeredHomeomorphCircle_closed E x s
    have hf₀ : ∀ t, f t ≠ 0 := centeredHomeomorphCircle_ne_zero E x hs
    have hpath (t : I) : planarCirclePath x s t ∈ closedBall x r := by
      rw [mem_closedBall, dist_planarCirclePath x hs.le t]
      exact hsr
    let dLoop : C(I, ℂ) := ⟨fun t => d (planarCirclePath x s t),
      continuous_circle_restriction
        (continuousOn_of_forall_continuousAt fun _ hz => (hrA hz).2.2.2) (fun t _ => hpath t)⟩
    have hdp : dLoop 0 = dLoop 1 := congrArg d (planarCirclePath_closed x s)
    obtain ⟨hdn, hWindD⟩ := complexLoopWinding_eq_zero_of_close_to_const dLoop hdp hd₀
      (fun t => (hrA (hpath t)).2.2.1)
    let FLoop := (f ^ m) * dLoop
    have hFLoop (t : I) : FLoop t = F (planarCirclePath x s t) := (hrA (hpath t)).2.1.symm
    have hFP : FLoop 0 = FLoop 1 := by simp only [FLoop, ContinuousMap.mul_apply, ContinuousMap.pow_apply, hf, hdp]
    have hFN (t : I) : FLoop t ≠ 0 := mul_ne_zero (pow_ne_zero m (hf₀ t)) (hdn t)
    have hFwind : complexLoopWinding FLoop hFP hFN = (m : ℤ) := by
      have hF := complexLoopWinding_mul (f ^ m) dLoop
        (by simp only [ContinuousMap.pow_apply, hf]) hdp (fun t => pow_ne_zero m (hf₀ t)) hdn
      rw [complexLoopWinding_pow f hf hf₀, hWindD, add_zero] at hF
      rw [show complexLoopWinding f hf hf₀ = 1 from winding_of_normalized_planar_homeomorph E hInf x hs,
        mul_one] at hF
      exact hF
    refine ⟨conjugateComplexLoop FLoop, fun t => congrArg conj (hFLoop t), congrArg conj hFP,
      fun t => (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 (hFN t), ?_⟩
    rw [complexLoopWinding_conjugate FLoop hFP hFN, hFwind]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_isolated_zero_negative_winding_of_Stoilow
