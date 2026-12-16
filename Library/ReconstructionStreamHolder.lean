import ReconstructionStreamHolderReflect

/-!
# The stream-function `C^α` premise from interior De Giorgi–Nash

`ReconstructionFlatStreamHolderPremise` is proved from the interior De Giorgi–Nash estimate for
divergence-form equations with a bounded divergence right-hand side and measurable coefficients,
`ReconstructionDeGiorgiDivergencePremise` (Gilbarg–Trudinger, Theorem 8.24; textbook), stated
for Lipschitz weak solutions on an open subset of the plane. That premise is proved in
`ReconstructionStreamHolderBridge` (`reconstructionDeGiorgiDivergencePremise_holds`), which also
records the unconditional `reconstructionFlatStreamHolderPremise_holds`.

Proof (`reconstructionFlatStreamHolderPremise_of_deGiorgi`). Subtract the face datum:
`v = w - φ`, `G = g - φg`, `f' = f + a φg`, so that `∇S = rghRot (a G + f')` and `v = 0` on the
face. Fold the patch (`ReconstructionStreamHolderReflect`): on `Ω = rshHat ⁻¹' B(q₀, r)`, the odd
reflection of `v` is `C¹` with weakly curl-free gradient `G̃`, and `u = S ∘ rshHat` is Lipschitz
with `∇u = rghRot (â G̃ + f̃)` off the face. Hence `u` solves
`div (rshConj â ∇u + rsJ â⁻¹ f̃) = 0` weakly on `Ω`, with coefficients elliptic with constants
`λ / max(Λ, λ)²` and `2/λ`, and a field bounded by `κ M`, `κ = 1 + 2 (1 + Λ⁺) / λ`. Since
`cthickening (r/4) K(q₀, r/2) ⊆ Ω` and `u = S` on `K(q₀, r/2)`, the interior estimate gives the
claim, with exponent and constant depending only on `λ, Λ, r`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **Interior De Giorgi–Nash estimate with a divergence right-hand side** (Gilbarg–Trudinger,
Theorem 8.24; textbook). For measurable coefficients `A`, elliptic with constant `λ` and bounded
by `Λ` on an open `Ω ⊆ ℝ²`, a Lipschitz weak solution `u` of `∂ᵢ(Aⁱʲ ∂ⱼu + Fⁱ) = 0` on
`Ω` with `|u| ≤ M` and `‖F‖ ≤ M` is `α`-Hölder with constant `C M` on every set `K` whose closed
`R`-thickening lies in `Ω`; `α` and `C` depend only on `λ, Λ, R`. -/
def ReconstructionDeGiorgiDivergencePremise : Prop :=
  ∀ (lam Lam R : ℝ), 0 < lam → 0 < R → ∃ α : ℝ≥0, 0 < α ∧ ∃ C : ℝ,
  ∀ (Ω K : Set ChartPlane) (A : ChartPlane → Covector →L[ℝ] Covector)
    (F : ChartPlane → Covector) (u : ChartPlane → ℝ) (M : ℝ≥0),
    IsOpen Ω → cthickening R K ⊆ Ω →
    AEStronglyMeasurable A (volume.restrict Ω) → AEStronglyMeasurable F (volume.restrict Ω) →
    (∀ x ∈ Ω, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ A x η ⬝ᵥ η) → (∀ x ∈ Ω, ‖A x‖ ≤ Lam) →
    (∀ x ∈ Ω, ‖F x‖ ≤ M) →
    (∃ L : ℝ≥0, LipschitzOnWith L u Ω) → (∀ x ∈ Ω, |u x| ≤ M) →
    (∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ x in Ω, fderiv ℝ χ x (WithLp.toLp 2 (A x (chartDifferential u x) + F x)) = 0) →
    HolderOnWith (C * M).toNNReal α u K

theorem rsh_hasFDerivAt_of_chart {u : ChartPlane → ℝ} {ξ : Covector} {q : ChartPlane}
    (h : DifferentiableAt ℝ u q ∧ chartDifferential u q = ξ) : HasFDerivAt u (rbLin ξ) q := by
  rw [← h.2, ← rb_fderiv_eq_rbLin]; exact h.1.hasFDerivAt

theorem rsh_continuousOn_of_modulus {s : Set ChartPlane} {a : ChartPlane → Covector →L[ℝ] Covector}
    {δ : ℝ → ℝ} (hδ : ∀ ε : ℝ, 0 < ε → 0 < δ ε)
    (h : ∀ ε : ℝ, 0 < ε → ∀ x ∈ s, ∀ y ∈ s, dist x y < δ ε → dist (a x) (a y) ≤ ε) :
    ContinuousOn a s := by
  refine Metric.continuousOn_iff.2 fun b hb ε hε => ⟨δ (ε / 2), hδ _ (half_pos hε),
    fun x hx hxb => ?_⟩
  exact (h (ε / 2) (half_pos hε) x hx b hb hxb).trans_lt (half_lt_self hε)

/-- **The stream-function premise** from the interior De Giorgi–Nash premise. -/
theorem reconstructionFlatStreamHolderPremise_of_deGiorgi
    (hDG : ReconstructionDeGiorgiDivergencePremise) : ReconstructionFlatStreamHolderPremise := by
  intro lam Lam r δ hlam hr hδ
  set Lam₁ : ℝ := max Lam lam with hLam₁
  have hLam₁0 : 0 < Lam₁ := lt_max_of_lt_right hlam
  set Lp : ℝ := max Lam 0 with hLp
  have hLp0 : 0 ≤ Lp := le_max_right _ _
  set κ : ℝ := 1 + 2 / lam * (1 + Lp) with hκ
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ 2 / lam * (1 + Lp) := by positivity
    simp only [κ]; linarith
  obtain ⟨α, hα, C, hC⟩ := hDG (lam / Lam₁ ^ 2) (2 / lam) (r / 4) (by positivity) (by positivity)
  refine ⟨α, hα, C * κ, ?_⟩
  intro q₀ a f g φg w φ S M hq₀ hell hbd hδa hfc hfM hφc hφd hφM hφL hwc hwM hwd hgc hface
    hSc hSM hSd
  set K := rrClosedPatch q₀ r with hK
  -- Subtract the face datum.
  set v : ChartPlane → ℝ := fun q => w q - φ q with hv
  set G : ChartPlane → Covector := fun q => g q - φg q with hG
  set f' : ChartPlane → Covector := fun q => f q + a q (φg q) with hf'
  have haK : ContinuousOn a K := rsh_continuousOn_of_modulus hδ hδa
  have d : RshFace q₀ r v G := by
    refine ⟨hq₀, hr, hwc.sub hφc, fun q hq => ?_, hgc.sub hφL.continuousOn, fun q hq h0 => ?_⟩
    · have h := (rsh_hasFDerivAt_of_chart (hwd q hq)).sub (rsh_hasFDerivAt_of_chart (hφd q hq))
      rw [← map_sub] at h
      exact ⟨h.differentiableAt, rsh_chartDifferential_of_hasFDerivAt h⟩
    · simp [v, hface q hq h0]
  have hSd' : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ S q ∧
      chartDifferential S q = rghRot (a q (G q) + f' q) := by
    intro q hq
    refine ⟨(hSd q hq).1, ?_⟩
    rw [(hSd q hq).2]
    congr 1
    simp only [G, f', map_sub]
    abel
  have hf'M : ∀ q ∈ K, ‖f' q‖ ≤ (1 + Lp) * M := by
    intro q hq
    have h1 := (a q).le_opNorm (φg q)
    have h2 : ‖a q‖ ≤ Lp := (hbd q hq).trans (le_max_left _ _)
    have h3 := (hφM q hq).2
    calc ‖f' q‖ ≤ ‖f q‖ + ‖a q (φg q)‖ := norm_add_le _ _
      _ ≤ M + Lp * M := by
          gcongr
          · exact hfM q hq
          · exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) hLp0)
      _ = (1 + Lp) * M := by ring
  have hf'c : ContinuousOn f' K := hfc.add (haK.clm_apply hφL.continuousOn)
  -- The folded problem.
  set Ω := rshDom q₀ r with hΩ
  set A : ChartPlane → Covector →L[ℝ] Covector := fun x => rshConj (rshCoef a x) with hA
  set F : ChartPlane → Covector := fun x => rsJ (Ring.inverse (rshCoef a x) (rshOddG f' x))
    with hF
  set u : ChartPlane → ℝ := S ∘ rshHat with hu
  set κN : ℝ≥0 := ⟨κ, by linarith⟩ with hκN
  have hΩo := rshDom_isOpen q₀ r
  have hell' : ∀ x ∈ Ω, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ rshCoef a x η ⬝ᵥ η :=
    fun x hx η => rsh_coef_elliptic hell hx η
  have hunit : ∀ x ∈ Ω, IsUnit (rshCoef a x) := fun x hx =>
    rsh_isUnit_of_elliptic hlam (hell' x hx)
  -- Measurability, through continuity off the face.
  set Z : Set ChartPlane := {x | x 0 = 0} with hZ
  have hZm : MeasurableSet Z := (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
  have hres : volume.restrict (Ω \ Z) = volume.restrict Ω :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self rs_volume_face)
  have hinvc : ∀ x ∈ Ω \ Z, ContinuousAt (fun y => Ring.inverse (rshCoef a y)) x := by
    intro x hx
    exact (NormedRing.inverse_continuousAt (hunit x hx.1).unit).comp_of_eq
      (rsh_coef_continuousAt haK hx.1 hx.2) (hunit x hx.1).unit_spec.symm
  have hAm : AEStronglyMeasurable A (volume.restrict Ω) := by
    rw [← hres]
    refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) (hΩo.measurableSet.diff hZm)
    have hT : Continuous fun B : Covector →L[ℝ] Covector => -(rsJ.comp (B.comp rsJ)) :=
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).neg
    exact (hT.continuousAt.comp (hinvc x hx)).continuousWithinAt
  have hFm : AEStronglyMeasurable F (volume.restrict Ω) := by
    rw [← hres]
    refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) (hΩo.measurableSet.diff hZm)
    exact (rsJ.continuous.continuousAt.comp
      ((hinvc x hx).clm_apply (rsh_oddG_continuousAt hf'c hx.1 hx.2))).continuousWithinAt
  -- Lipschitz bound for `S`.
  have hKc : IsCompact K := rb_isCompact_rrClosedPatch q₀ r
  obtain ⟨B₀, hB₀⟩ := hKc.exists_bound_of_continuousOn ((haK.clm_apply hgc).add hfc)
  set B := max B₀ 0
  set L : ℝ := ‖rbLin‖ * (‖rghRot‖ * B) with hL
  have hL0 : 0 ≤ L := by positivity
  have hSL := rgh_lipschitz_closedPatch hq₀ hr hSc (L := L) fun q hq => ⟨(hSd q hq).1, by
    rw [rb_fderiv_eq_rbLin, (hSd q hq).2]
    refine (rbLin.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (rghRot.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hB₀ q (rrPatch_subset_rrClosedPatch q₀ r hq)).trans (le_max_left _ _)) (norm_nonneg _))⟩
  have hLip : LipschitzOnWith L.toNNReal u Ω := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hL0]
    exact (hSL _ (rshHat_mem_closedPatch hx) _ (rshHat_mem_closedPatch hy)).trans
      (mul_le_mul_of_nonneg_left (rshHat_dist_le x y) hL0)
  -- The weak equation.
  have hweak : ∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ x in Ω, fderiv ℝ χ x (WithLp.toLp 2 (A x (chartDifferential u x) + F x)) = 0 := by
    intro χ hχ hχc hχs
    have hae : ∀ᵐ x ∂(volume.restrict Ω),
        fderiv ℝ χ x (WithLp.toLp 2 (A x (chartDifferential u x) + F x)) =
          -fderiv ℝ χ x (WithLp.toLp 2 (rsJ (rshOddG G x))) := by
      have h0 : ∀ᵐ x ∂(volume : Measure ChartPlane), x ∉ Z :=
        measure_eq_zero_iff_ae_notMem.1 rs_volume_face
      filter_upwards [ae_restrict_mem hΩo.measurableSet, ae_restrict_of_ae h0] with x hx hxZ
      have hg := (rsh_stream_grad hSd' hx hxZ).2
      have hid := rsh_conj_identity (hunit x hx) (rshOddG G x) (rshOddG f' x)
      simp only [A, F, u, hg, hid, WithLp.toLp_neg, map_neg]
    rw [integral_congr_ae hae, integral_neg,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hχs h)],
      d.curl hχ hχc hχs, neg_zero]
  -- Apply the interior estimate.
  have key := hC Ω (rrClosedPatch q₀ (r / 2)) A F u (κN * M) hΩo (rsh_cthickening_subset hr)
    hAm hFm
    (fun x hx η => rsh_rshConj_elliptic hlam hLam₁0 (hell' x hx)
      ((rsh_coef_norm_le hbd hx).trans (le_max_left _ _)) η)
    (fun x hx => rsh_norm_rshConj_le hlam (hell' x hx))
    (fun x hx => by
      simp only [F, rsh_rsJ_norm]
      refine (rsh_norm_inverse_le hlam (hell' x hx) _).trans ?_
      have h1 := rsh_oddG_norm_le hf'M hx
      have hM0 := M.coe_nonneg
      push_cast
      calc 2 / lam * ‖rshOddG f' x‖ ≤ 2 / lam * ((1 + Lp) * M) := by gcongr
        _ ≤ κ * M := by simp only [κ]; nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 / lam * (1 + Lp)) hM0])
    ⟨L.toNNReal, hLip⟩
    (fun x hx => by
      push_cast
      exact (hSM _ (rshHat_mem_closedPatch hx)).trans (le_mul_of_one_le_left M.coe_nonneg hκ1))
    hweak
  intro x hx y hy
  have h := key x hx y hy
  simp only [u, Function.comp_apply, rshHat_of_nonneg hx.2, rshHat_of_nonneg hy.2] at h
  convert h using 3
  rw [NNReal.coe_mul, mul_assoc]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionFlatStreamHolderPremise_of_deGiorgi
