import ConductivityFactorInverse
import BregmanUniformFlux
import L2CutoffDensity

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PLaplaceGenus
noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

local instance : MeasurableSpace Plane := borel Plane
local instance : BorelSpace Plane := ⟨rfl⟩
local instance : MeasurableSpace (Plane →L[ℝ] Plane) := borel (Plane →L[ℝ] Plane)
local instance : BorelSpace (Plane →L[ℝ] Plane) := ⟨rfl⟩

private noncomputable def planeEquiv : Plane ≃L[ℝ] Covector :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

private theorem continuous_flatFluxVector {p : ℝ} (hp : 2 < p) :
    Continuous (fluxVector p 1) := by
  have hm : Continuous (fun v : Covector => (1 : Mat₂)⁻¹ *ᵥ v) :=
    continuous_const.matrix_mulVec continuous_id
  have hq : Continuous (lengthSq (1 : Mat₂)) := continuous_id.dotProduct hm
  unfold fluxVector
  exact (continuous_const.mul (hq.rpow_const (fun _ => Or.inr (by linarith)))).smul hm

/-- The pointwise flux secant in the original Euclidean coordinates. -/
noncomputable def flatFluxQuotient (p t : ℝ) (a c : Plane) : Plane :=
  planeEquiv.symm (t⁻¹ • (fluxVector p 1 (planeEquiv a + t • planeEquiv c) -
    fluxVector p 1 (planeEquiv a)))

private theorem continuous_flatFluxQuotient {p : ℝ} (hp : 2 < p) (t : ℝ) :
    Continuous (fun z : Plane × Plane => flatFluxQuotient p t z.1 z.2) := by
  have ha := planeEquiv.continuous.comp (continuous_fst : Continuous (Prod.fst : Plane × Plane → Plane))
  have hc := planeEquiv.continuous.comp (continuous_snd : Continuous (Prod.snd : Plane × Plane → Plane))
  have hf := continuous_flatFluxVector hp
  have hshift : Continuous (fun z : Plane × Plane => planeEquiv z.1 + t • planeEquiv z.2) :=
    ha.add ((continuous_const (y := t)).smul hc)
  have hsec : Continuous (fun z : Plane × Plane =>
      t⁻¹ • (fluxVector p 1 (planeEquiv z.1 + t • planeEquiv z.2) -
        fluxVector p 1 (planeEquiv z.1))) :=
    (continuous_const (y := t⁻¹)).smul ((hf.comp hshift).sub (hf.comp ha))
  exact planeEquiv.symm.continuous.comp hsec

private theorem measurable_flatFluxQuotient {X : Type*} [MeasurableSpace X]
    {p : ℝ} (hp : 2 < p) (t : ℝ) {a c : X → Plane}
    (ha : Measurable a) (hc : Measurable c) :
    Measurable (fun x => flatFluxQuotient p t (a x) (c x)) := by
  let F : Plane × Plane → Plane := fun z => flatFluxQuotient p t z.1 z.2
  let G : X → Plane × Plane := fun x => (a x, c x)
  have hF : Measurable F := (continuous_flatFluxQuotient hp t).measurable
  have hG : Measurable G := ha.prodMk hc
  change Measurable (F ∘ G)
  exact hF.comp hG

private theorem measurable_clm_eval :
    Measurable (fun z : (Plane →L[ℝ] Plane) × Plane => z.1 z.2) :=
  (continuous_fst.clm_apply continuous_snd).measurable

private theorem flatFluxQuotient_zero (p t : ℝ) (a : Plane) :
    flatFluxQuotient p t a 0 = 0 := by
  simp [flatFluxQuotient]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a bounded weighted direction supported away from the zero background,
invert the conductivity factor to obtain a comparison direction in Lp.
The transported flux secant then converges in L² to the weighted direction. -/
theorem exists_flatCutoff_dual {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ⊤)
    (a : Lp Plane p μ) (g : Lp Plane 2 μ) {δ R M : ℝ} (hδ : 0 < δ)
    (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ M ∧ (g x ≠ 0 → δ ≤ ‖a x‖ ∧ ‖a x‖ ≤ R)) :
    ∃ (c : X → Plane) (A : ℝ → X → Plane) (hA : ∀ t, MemLp (A t) 2 μ),
      MemLp c p μ ∧
      (∀ᵐ x ∂μ, conductivityFactor p.toReal 1 (WithLp.ofLp (a x)) *ᵥ WithLp.ofLp (c x) =
        WithLp.ofLp (g x)) ∧
      Tendsto (fun t => (hA t).toLp (A t)) (𝓝[≠] (0 : ℝ)) (𝓝 g) ∧
      ∀ t x (b : Plane),
        ((conductivityFactor p.toReal 1 (WithLp.ofLp (a x)) *ᵥ WithLp.ofLp b) ⬝ᵥ
          WithLp.ofLp (A t x)) =
        (WithLp.ofLp b) ⬝ᵥ WithLp.ofLp (flatFluxQuotient p.toReal t (a x) (c x)) := by
  classical
  have hpR : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hpTop hp
  have hp1 : 1 < p.toReal := by linarith
  have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
  let a₀ : X → Plane := a
  let g₀ : X → Plane := g
  let P : Set Plane := {v | δ ≤ ‖v‖} ∩ Metric.closedBall 0 R
  have hP : IsCompact P :=
    (isCompact_closedBall (0 : Plane) R).inter_left (isClosed_le continuous_const continuous_norm)
  let S : Set X := {x | δ ≤ ‖a₀ x‖ ∧ ‖a₀ x‖ ≤ R ∧ ‖g₀ x‖ ≤ M}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const (Lp.stronglyMeasurable a).norm.measurable).inter
      ((measurableSet_le (Lp.stronglyMeasurable a).norm.measurable measurable_const).inter
        (measurableSet_le (Lp.stronglyMeasurable g).norm.measurable measurable_const))
  have haP {x : X} (hx : x ∈ S) : a₀ x ∈ P :=
    ⟨hx.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2.1⟩
  have hPne {v : Plane} (hv : v ∈ P) : WithLp.ofLp v ≠ 0 := by
    intro h
    have hv0 : v = 0 := WithLp.ofLp_injective 2 h
    have hn : δ ≤ ‖v‖ := hv.1
    rw [hv0, norm_zero] at hn
    exact (not_le_of_gt hδ) hn
  let I (v : Plane) := conductivityFactorInvCLM p.toReal 1 (WithLp.ofLp v)
  let J (v : Plane) := conductivityFactorInvTransposeCLM p.toReal 1 (WithLp.ofLp v)
  obtain ⟨N, hN⟩ := exists_annulus_conductivityFactor_inverse_bound hp1 hG hδ R
  have hIJ {x : X} (hx : x ∈ S) : ‖I (a₀ x)‖ ≤ N ∧ ‖J (a₀ x)‖ ≤ N :=
    hN _ hx.1 hx.2.1
  obtain ⟨hIc, hJc⟩ := continuousOn_conductivityFactor_inverses hp1 hG
  have hmI : Measurable I := (measurable_of_continuousOn_compl_singleton 0 hIc).comp planeEquiv.continuous.measurable
  have hmJ : Measurable J := (measurable_of_continuousOn_compl_singleton 0 hJc).comp planeEquiv.continuous.measurable
  have hm_a : Measurable a₀ := (Lp.stronglyMeasurable a).measurable
  let c := S.indicator (fun x => I (a₀ x) (g₀ x))
  let q (t : ℝ) (x : X) := flatFluxQuotient p.toReal t (a₀ x) (c x)
  let A (t : ℝ) := S.indicator (fun x => J (a₀ x) (q t x))
  have hcm : Measurable c :=
    (measurable_clm_eval.comp ((hmI.comp hm_a).prodMk (Lp.stronglyMeasurable g).measurable)).indicator hS
  have hq_m (t : ℝ) : Measurable (q t) :=
    measurable_flatFluxQuotient hpR t hm_a hcm
  have hAm (t : ℝ) : Measurable (A t) :=
    (measurable_clm_eval.comp ((hmJ.comp hm_a).prodMk (hq_m t))).indicator hS
  let L : ℝ := N * max M 0
  have hL : 0 ≤ L := by positivity
  have hcB (x : X) : ‖c x‖ ≤ L := by
    by_cases hx : x ∈ S
    · rw [show c x = I (a₀ x) (g₀ x) from indicator_of_mem hx _]
      exact ((I (a₀ x)).le_opNorm _).trans
        (mul_le_mul (hIJ hx).1 (hx.2.2.trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
    · simp [c, hx, hL]
  have hc : MemLp c p μ := MemLp.of_bound hcm.aestronglyMeasurable L (Eventually.of_forall hcB)
  let K : Set (Plane × Plane) := P ×ˢ Metric.closedBall 0 L
  have hK : IsCompact K := hP.prod (isCompact_closedBall (0 : Plane) L)
  have haK {x : X} (hx : x ∈ S) : (a₀ x, c x) ∈ K :=
    ⟨haP hx, by simpa only [Metric.mem_closedBall, dist_zero_right] using hcB x⟩
  have hA (t : ℝ) : MemLp (A t) 2 μ := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_flatFluxQuotient hpR t).norm.continuousOn
    apply MemLp.of_bound (hAm t).aestronglyMeasurable (N * max C 0)
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · rw [show A t x = J (a₀ x) (q t x) from indicator_of_mem hx _]
      have hq : ‖q t x‖ ≤ C := hC ⟨(a₀ x, c x), haK hx, rfl⟩
      exact ((J (a₀ x)).le_opNorm _).trans
        (mul_le_mul (hIJ hx).2 (hq.trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
    · simp [A, hx, mul_nonneg (by positivity : 0 ≤ (N : ℝ)) (le_max_right _ _)]
  let e := planeEquiv
  let T : ℝ := ‖e.symm.toContinuousLinearMap‖
  have hT : 0 ≤ T := norm_nonneg _
  let K' : Set (Covector × Covector) := (fun z : Plane × Plane => (e z.1, e z.2)) '' K
  have hK' : IsCompact K' :=
    hK.image ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))
  have hK'ne (z : Covector × Covector) (hz : z ∈ K') : z.1 ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := hz
    exact hPne hv.1
  have hlim : ∀ ε > 0, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ, ‖A t x - g₀ x‖ ≤ ε := by
    intro ε hε
    let η := ε / ((N + 1 : ℝ) * (T + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨r, hr, hrq⟩ := exists_uniform_directional_flux_quotient_bound_const_metric p.toReal
      hG hK' hK'ne hη
    have htr : {t : ℝ | |t| < r} ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (by simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hr)
    filter_upwards [htr, self_mem_nhdsWithin] with t ht htn
    have ht0 : 0 < |t| := abs_pos.mpr htn
    filter_upwards [hg] with x hxg
    by_cases hx : x ∈ S
    · let B := conductivityFactor p.toReal 1 (WithLp.ofLp (a₀ x))
      let d := e.symm (conductivity p.toReal 1 (e (a₀ x)) *ᵥ e (c x))
      have hc_eq : c x = I (a₀ x) (g₀ x) := indicator_of_mem hx _
      have hA_eq : A t x = J (a₀ x) (q t x) := indicator_of_mem hx _
      have hrec : J (a₀ x) d = g₀ x := by
        apply WithLp.ofLp_injective 2
        change B⁻¹ᵀ *ᵥ (conductivity p.toReal 1 (WithLp.ofLp (a₀ x)) *ᵥ WithLp.ofLp (c x)) =
          WithLp.ofLp (g₀ x)
        rw [hc_eq]
        exact conductivityFactor_invTranspose_mul_conductivity_mul_inv hp1 hG (hPne (haP hx)) _
      have hraw : ‖t⁻¹ • (fluxVector p.toReal 1 (e (a₀ x) + t • e (c x)) -
          fluxVector p.toReal 1 (e (a₀ x))) -
          conductivity p.toReal 1 (e (a₀ x)) *ᵥ e (c x)‖ ≤ η :=
        hrq t ht0 ht (e (a₀ x), e (c x)) ⟨(a₀ x, c x), haK hx, rfl⟩
      have hdiff : ‖q t x - d‖ ≤ T * η := by
        change ‖e.symm _ - e.symm _‖ ≤ T * η
        rw [← e.symm.map_sub]
        exact (e.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hraw hT)
      rw [hA_eq, ← hrec, ← map_sub]
      calc
        _ ≤ N * (T * η) := ((J (a₀ x)).le_opNorm _).trans
          (mul_le_mul (hIJ hx).2 hdiff (norm_nonneg _) (by positivity))
        _ = (N * T) * η := by ring
        _ ≤ ((N + 1 : ℝ) * (T + 1)) * η :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) (by linarith) hT (by positivity)) hη.le
        _ = ε := by dsimp [η]; field_simp
    · have hgz : g₀ x = 0 := by
        by_contra h
        exact hx ⟨(hxg.2 h).1, (hxg.2 h).2, hxg.1⟩
      simp [A, hx, hgz, hε.le]
  have hBg : ∀ᵐ x ∂μ, conductivityFactor p.toReal 1 (WithLp.ofLp (a₀ x)) *ᵥ WithLp.ofLp (c x) =
      WithLp.ofLp (g₀ x) := by
    filter_upwards [hg] with x hxg
    by_cases hx : x ∈ S
    · let B := conductivityFactor p.toReal 1 (WithLp.ofLp (a₀ x))
      have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr
        (conductivityFactor_det_ne_zero hp1 hG (hPne (haP hx)))
      rw [show c x = I (a₀ x) (g₀ x) from indicator_of_mem hx _]
      change B *ᵥ (B⁻¹ *ᵥ WithLp.ofLp (g₀ x)) = _
      rw [mulVec_mulVec, B.mul_nonsing_inv hB, one_mulVec]
    · have hgz : g₀ x = 0 := by
        by_contra h
        exact hx ⟨(hxg.2 h).1, (hxg.2 h).2, hxg.1⟩
      simp [c, hx, hgz]
  refine ⟨c, A, hA, hc, hBg, ?_, ?_⟩
  · simpa only [Lp.toLp_coeFn] using tendsto_toLp_two_of_uniform_ae hA (Lp.memLp g) hlim
  · intro t x b
    change ((conductivityFactor _ 1 (WithLp.ofLp (a₀ x)) *ᵥ WithLp.ofLp b) ⬝ᵥ
      WithLp.ofLp (A t x)) = WithLp.ofLp b ⬝ᵥ WithLp.ofLp (q t x)
    by_cases hx : x ∈ S
    · rw [show A t x = J (a₀ x) (q t x) from indicator_of_mem hx _]
      exact conductivityFactor_pair_invTranspose hp1 hG (hPne (haP hx)) _ _
    · simp [A, q, c, hx, flatFluxQuotient_zero]

end

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatCutoff_dual
