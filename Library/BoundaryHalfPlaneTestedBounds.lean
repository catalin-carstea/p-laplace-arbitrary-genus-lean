import BoundaryHalfPlaneDualCutoff

open MeasureTheory Set Filter Complex FourierTransform
open scoped Topology ComplexConjugate InnerProductSpace

noncomputable section

namespace PLaplaceGenus

/-- Polarized Plancherel in the manuscript angular-frequency normalization. -/
theorem angularFourierIntegral_inner_eq {g h : ℝ → ℂ}
    (hg : Measurable g) (hh : Measurable h)
    (hg₁ : Integrable g) (hh₁ : Integrable h)
    (hg₂ : MemLp g 2 volume) (hh₂ : MemLp h 2 volume) :
    (∫ S, conj (angularFourierIntegral g S) * angularFourierIntegral h S) =
      ∫ ξ, conj (g ξ) * h ξ := by
  let s := 2 * Real.pi
  have hs : 0 < s := by dsimp [s]; positivity
  let hG := memLp_scaledFrequency hs hg hg₂
  let hH := memLp_scaledFrequency hs hh hh₂
  let G := hG.toLp (scaledFrequency s g)
  let H := hH.toLp (scaledFrequency s h)
  let u := angularFourierInverse g hg hg₂
  let v := angularFourierInverse h hh hh₂
  have hu : u =ᵐ[volume] angularFourierIntegral g :=
    ae_angularFourierInverse_eq_integral g hg hg₁ hg₂
  have hv : v =ᵐ[volume] angularFourierIntegral h :=
    ae_angularFourierInverse_eq_integral h hh hh₁ hh₂
  calc
    _ = ⟪u, v⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu, hv] with S hSg hSh
      simp only [RCLike.inner_apply', hSg, hSh]
    _ = ⟪G, H⟫_ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.inner_map_map G H
    _ = ∫ ν, conj (scaledFrequency s g ν) * scaledFrequency s h ν := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hG.coeFn_toLp, hH.coeFn_toLp] with ν hνg hνh
      rw [RCLike.inner_apply']
      exact congrArg₂ (fun a b : ℂ => conj a * b) hνg hνh
    _ = (s : ℂ) * (∫ ν : ℝ, (fun ξ => conj (g ξ) * h ξ) (s * ν)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun ν => by
        simp only [scaledFrequency, map_mul, Complex.conj_ofReal]
        have hsq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
        linear_combination (conj (g (s * ν)) * h (s * ν)) * hsq
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun ξ => conj (g ξ) * h ξ) s,
        abs_of_nonneg (inv_nonneg.mpr hs.le), Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_mul]

theorem halfPlaneStreamExtension_outward_at_zero {a b c : ℝ} (hc : 0 < c)
    (hd : 0 ≤ a * c - b ^ 2) {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ)) (S : ℝ) :
    deriv (fun s => halfPlaneStreamExtension a b c g s 0) S =
      angularFourierIntegral (fun ξ => ((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ) * g ξ) S := by
  have hS : ∀ ξ : ℝ, (Complex.I * (ξ : ℂ)) * halfPlaneStreamSymbol a b c ξ =
      (halfPlaneDetFactor a b c * |ξ| : ℝ) := by
    intro ξ
    have h := congrArg Prod.snd (halfPlaneStreamSymbol_derivatives a b c ξ hc.ne' hd)
    change -(Complex.I * (ξ : ℂ)) * halfPlaneStreamSymbol a b c ξ =
      (halfPlaneFluxSymbol a b c ξ).2 at h
    rw [halfPlaneFluxSymbol_normal a b c ξ hc.ne'] at h
    linear_combination -h
  have hm := integrable_streamSymbol_mul a b c hg
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) *
      (halfPlaneStreamSymbol a b c ξ * g ξ)) := by
    simpa only [mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  unfold halfPlaneStreamExtension
  rw [(hasDerivAt_halfPlaneExtension_tangent hc hm hmS S le_rfl).deriv, halfPlaneExtension_at_zero]
  congr 1
  funext ξ
  rw [← mul_assoc, hS]

private theorem schwartz_integrable_tangent (g : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) := by
  refine (g.integrable_pow_mul (volume : Measure ℝ) 1).mono'
    (((Complex.continuous_ofReal.measurable.const_mul _).mul
      g.continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  simp [Complex.norm_real]

private theorem schwartz_memLp_outward (a b c : ℝ) (g : SchwartzMap ℝ ℂ) :
    let h := fun ξ : ℝ => ((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ) * g ξ
    Measurable h ∧ Integrable h ∧ MemLp h 2 volume := by
  intro h
  let d := halfPlaneDetFactor a b c
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hm₀ : Measurable (fun ξ : ℝ => ((d * |ξ| : ℝ) : ℂ)) := by
    fun_prop
  have hm : Measurable h := hm₀.mul g.continuous.measurable
  refine ⟨hm, ?_, ?_⟩
  · refine ((g.integrable_pow_mul (volume : Measure ℝ) 1).const_mul d).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ halfPlaneDetFactor a b c from hd), abs_abs, pow_one, mul_assoc]
  · let C := SchwartzMap.seminorm ℝ 0 0 g
    have hInt := (g.integrable_pow_mul (volume : Measure ℝ) 2).const_mul (d ^ 2 * C)
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    refine hInt.mono' (hm.norm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖((d * |ξ| : ℝ) : ℂ) * g ξ‖ ^ (2 : ℕ) ≤ d ^ 2 * C * (‖ξ‖ ^ (2 : ℕ) * ‖g ξ‖)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd, abs_abs, mul_pow]
    have hB := g.norm_le_seminorm ℝ ξ
    rw [Real.norm_eq_abs]
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hB
        (show 0 ≤ d ^ (2 : ℕ) * |ξ| ^ (2 : ℕ) * ‖g ξ‖ by positivity)

/-- Pairing the compactly supported cutoff stream current with the test's
Schwartz trace gives the exact determinant-weighted boundary energy. -/
theorem halfPlaneCutoffStreamFlux_boundary_pairing {a b c R : ℝ}
    (hc : 0 < c) (hd : 0 ≤ a * c - b ^ 2) (hR : 0 < R)
    (η : SchwartzMap ℝ ℂ) (hη : ∀ S, R ≤ |S| → η S = 0) :
    let g := angularSchwartzFourier η
    (∫ S, conj (η S) * (-(halfPlaneCutoffStreamFlux a b c g R S 0).2)) =
      (halfPlaneDetFactor a b c : ℂ) * ∫ ξ, (|ξ| * ‖g ξ‖ ^ (2 : ℕ) : ℝ) := by
  intro g
  let h := fun ξ : ℝ => ((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ) * g ξ
  have hdata := schwartz_memLp_outward a b c g
  calc
    _ = ∫ S, conj (angularFourierIntegral g S) * angularFourierIntegral h S := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro S
      have htrace : angularFourierIntegral g S = η S :=
        congrFun (angularFourierIntegral_angularSchwartzFourier η) S
      dsimp only
      rw [htrace]
      by_cases hs : |S| < R
      · rw [halfPlaneCutoffStreamFlux_outward_at_zero_unchanged hc hR g.integrable
          (schwartz_integrable_tangent g) hs,
          halfPlaneStreamExtension_outward_at_zero hc hd g.integrable (schwartz_integrable_tangent g)]
      · rw [hη S (le_of_not_gt hs), map_zero, zero_mul, zero_mul]
    _ = ∫ ξ, conj (g ξ) * h ξ := angularFourierIntegral_inner_eq
      g.continuous.measurable hdata.1 g.integrable hdata.2.1 (g.memLp 2 _) hdata.2.2
    _ = _ := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        dsimp only
        simp only [h, Complex.ofReal_mul]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        ring

/-- Given verified trial inequalities and convergence of the coefficients on
each fixed test support, the two cutoff tests determine the variational limit. -/
theorem halfPlane_tested_determinant_limit {ι : Type*} {l : Filter ι} {M : ι → ℝ}
    {P D : ℝ → ℝ} {Pvar Dvar : ℝ → ι → ℝ} {J : ℝ}
    (hP : Tendsto P atTop (𝓝 J)) (hD : Tendsto D atTop (𝓝 J))
    (hPvar : ∀ R > 0, Tendsto (Pvar R) l (𝓝 (P R)))
    (hDvar : ∀ R > 0, Tendsto (Dvar R) l (𝓝 (D R)))
    (hupper : ∀ R > 0, ∀ᶠ i in l, M i ≤ Pvar R i)
    (hlower : ∀ R > 0, ∀ᶠ i in l, 2 * J - Dvar R i ≤ M i) :
    Tendsto M l (𝓝 J) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    have hJ : J < 2 * J - x := by linarith
    obtain ⟨R, hR, hDR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hD.eventually (gt_mem_nhds hJ))).exists
    filter_upwards [(hDvar R hR).eventually (gt_mem_nhds hDR), hlower R hR] with i hi hi'
    linarith
  · intro y hy
    obtain ⟨R, hR, hPR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hP.eventually (gt_mem_nhds hy))).exists
    filter_upwards [(hPvar R hR).eventually (gt_mem_nhds hPR), hupper R hR] with i hi hi'
    exact hi'.trans_lt hi

end PLaplaceGenus

#print axioms PLaplaceGenus.angularFourierIntegral_inner_eq
#print axioms PLaplaceGenus.halfPlaneCutoffStreamFlux_boundary_pairing
#print axioms PLaplaceGenus.halfPlane_tested_determinant_limit
