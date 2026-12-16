import LocalSmoothLiftTangentialNaturalGradient
import BoundaryNaturalGradientBeltrami
import WeightedPChartNaturalGradient

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ContDiff ENNReal Topology Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

private theorem integral_chart_test_restrict {O D : Opens E} (hDO : D ≤ O)
    {J : E → E}
    (hweak : ∀ φ : 𝓓(O, ℝ), ∫ x in (O : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂Vol = 0)
    (φ : 𝓓(D, ℝ)) : ∫ x in (D : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂Vol = 0 := by
  let ψ : 𝓓(O, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hDO⟩
  let F := fun x => fderiv ℝ (φ : E → ℝ) x (J x)
  have hF (x : E) (hx : x ∉ D) : F x = 0 := by
    unfold F
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
  have h := hweak ψ
  change (∫ x in (O : Set E), F x ∂Vol) = 0 at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun hh => hx (hDO hh)))] at h
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hF).trans h

set_option maxHeartbeats 9500000 in
/-- Transfer the localized tangential estimate to the actual chart section
and apply the normal/critical-removal jet theorem to that same field. -/
theorem exists_chart_boundary_naturalGradient_jet_of_smooth_localization
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {U V D O H W : Opens E} (hUV : U ≤ V) (hVD : V ≤ D) (hDO : D ≤ O) (hDH : D ≤ H)
    [IsFiniteMeasure ((Vol).restrict (U : Set E))]
    (hshift : ∀ t : ℝ, MapsTo (· + t • e 1) H H)
    (hback : ∀ (t : ℝ) x, x + t • e 1 ∈ H → x ∈ H)
    (htV : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • e 1) V D)
    {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty) (hUK : (U : Set E) ⊆ K) (hKW : K ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    (hposD : ∀ x ∈ D, (A x).PosDef)
    {L : E → E →L[ℝ] E} (hLc : ContinuousOn L H)
    (hLD : ∀ x ∈ D, L x = pChartFluxFactor (A x))
    {m M Λ : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hL : ∀ x ∈ H, ‖L x‖ ≤ M ∧ ∀ z : E, m * ‖z‖ ≤ ‖L x z‖)
    (hLL : ∀ x ∈ H, ∀ y ∈ H, ‖L y - L x‖ ≤ Λ * ‖y - x‖)
    (u : W1p Vol O (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(O, ℝ), ∫ x in (O : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) ∂Vol = 0)
    (w lift : W1p Vol H (ENNReal.ofReal p))
    (hz : w - lift ∈ w1p0Submodule Vol H (ENNReal.ofReal p))
    (hGradD : (W1p.gradient w : E → E) =ᵐ[(Vol).restrict (D : Set E)] W1p.gradient u)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hfval : (W1p.value lift : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)] f)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηU : ∀ x ∈ U, η x = 1)
    (hηV : tsupport η ∩ (H : Set E) ⊆ V)
    {Bη : ℝ} (hBη : 0 ≤ Bη) (hgBη : ∀ x, ‖∇ η x‖ ≤ Bη) :
    let N := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u
    ∃ G : E → E →L[ℝ] E, ∃ κ B : ℝ, 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ B ∧
      HasWeakFDerivOn Vol U N G ∧
      MemLp N 2 ((Vol).restrict (U : Set E)) ∧ MemLp G 2 ((Vol).restrict (U : Set E)) ∧
      ∀ᵐ x ∂(Vol).restrict (U : Set E), ‖chartDerivativeBarZ (G x)‖ ≤
        κ * ‖chartDerivativeZ (G x)‖ + B * ‖conjugateChartIso (N x)‖ := by
  intro N
  let P := ENNReal.ofReal p
  let q := ENNReal.ofReal (p / (p - 1))
  have hqc := (Real.HolderConjugate.conjExponent (show 1 < p by linarith)).symm
  let _ : q.HolderConjugate P := hqc.ennrealOfReal
  let _ : Fact (1 ≤ q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hqc.lt.le⟩
  let Ju := fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))
  let Jw := fun x => factoredGradientFlux (p - 2) (L x) (W1p.gradient w x)
  have hJw : MemLp Jw q ((Vol).restrict (H : Set E)) :=
    memLp_factoredGradientFlux_of_le (by linarith : 1 < p) (Lp.memLp (W1p.gradient w))
      (hLc.aestronglyMeasurable H.isOpen.measurableSet) hM
      (ae_restrict_of_forall_mem H.isOpen.measurableSet fun x hx => (hL x hx).1)
  have hJEq : Jw =ᵐ[(Vol).restrict (D : Set E)] Ju := by
    filter_upwards [hGradD, ae_restrict_mem (μ := Vol) D.isOpen.measurableSet] with x hx hxD
    dsimp only [Jw, Ju]
    rw [hx, hLD x hxD, factoredGradientFlux_pChartFluxFactor p (hposD x hxD)]
  have hweakw (φ : 𝓓(D, ℝ)) :
      ∫ x in (D : Set E), ⟪Jw x, ∇ (φ : E → ℝ) x⟫_ℝ ∂Vol = 0 := by
    refine (integral_congr_ae ?_).trans (integral_chart_test_restrict hDO hweak φ)
    filter_upwards [hJEq] with x hx
    rw [hx, real_inner_comm]
    exact congrArg (fun F : E →L[ℝ] ℝ => F (Ju x))
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ (φ : E → ℝ) x))
  obtain ⟨T, hT, hNLp, hTLp⟩ := exists_weakLineDerivOn_naturalGradient_of_smooth_lift_local_weakFlux
    hp e (e.norm_eq_one 1) ((hUV.trans hVD).trans hDH) hshift hback
    hm hM hΛ hL hLL w lift hz hη hηc hη01 hηU hBη hgBη hf hfc hfval hJw
    hDH hVD hηV htV hweakw
  let uw := W1p.restrictL ((hUV.trans hVD).trans hDO) u
  let Nw := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient w
  let Nu := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient uw
  have hUN : Nu =ᵐ[(Vol).restrict (U : Set E)] N :=
    (W1p.gradient_restrictL_ae ((hUV.trans hVD).trans hDO) u).mono
      fun _ hx => congrArg (radialGradientPower _) hx
  have hWN : Nw =ᵐ[(Vol).restrict (U : Set E)] N :=
    (hGradD.filter_mono (ae_mono (Measure.restrict_mono_set Vol (hUV.trans hVD)))).mono
      fun _ hx => congrArg (radialGradientPower _) hx
  have hWN' : Nw =ᵐ[(Vol).restrict (U : Set E)] Nu := hWN.trans hUN.symm
  have hweaku (φ : 𝓓(U, ℝ)) : ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient uw x)))) ∂Vol = 0 := by
    refine (integral_congr_ae ?_).trans (integral_chart_test_restrict ((hUV.trans hVD).trans hDO) hweak φ)
    filter_upwards [W1p.gradient_restrictL_ae ((hUV.trans hVD).trans hDO) u] with x hx
    rw [hx]
  obtain ⟨G, κ, B, hκ, hκ₁, hB, hG, hNu, hGLp, hI⟩ :=
    exists_boundary_naturalGradient_jet_of_tangential_derivative hp hK hKn hUK hKW hA hpos
      uw hweaku (hT.congr_ae hWN') (hNLp.ae_eq hWN') hTLp
  refine ⟨G, κ, B, hκ, hκ₁, hB, hG.congr_ae hUN, hNu.ae_eq hUN, hGLp, ?_⟩
  filter_upwards [hI, hUN] with x hx hxN
  rwa [← hxN]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_chart_boundary_naturalGradient_jet_of_smooth_localization
