import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.IntegrationByParts

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ContDiff Distributions Gradient ENNReal InnerProductSpace
namespace TauCeti
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
private theorem setIntegral_extendByZeroₗᵢ_eq {p : ENNReal} [Fact (1 ≤ p)] (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) p)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (v : WithLp 2 (ℝ × E)) :
    ∫ x in (⊤ : Opens (WithLp 2 (ℝ × E))),
        (lineDeriv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x v *
            Sobolev1JetLp.value (Sobolev1JetLp.extendByZeroₗᵢ le_top
              (u : Sobolev1JetLp (volume : Measure (WithLp 2 (ℝ × E)))
                (normalHalfSpace (E := E) a) p)) x +
          φ x * Sobolev1JetLp.candidateWeakFDeriv (Sobolev1JetLp.extendByZeroₗᵢ le_top
              (u : Sobolev1JetLp (volume : Measure (WithLp 2 (ℝ × E)))
                (normalHalfSpace (E := E) a) p))
            x v) =
      ∫ x in normalHalfSpace (E := E) a,
        (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x v * W1p.value u x +
          φ x * ⟪v, W1p.gradient u x⟫_ℝ) := by
  have hH := (normalHalfSpace (E := E) a).isOpen.measurableSet
  have hφ : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have htop := (⊤ : Opens (WithLp 2 (ℝ × E))).isOpen.measurableSet
  have hsub : (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ⊆
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := subset_univ _
  have hval := (ae_restrict_iff' htop).1 (coeFn_extendByZeroLpₗᵢ ℝ hH.nullMeasurableSet hsub (W1p.value u))
  have hgrad := (ae_restrict_iff' htop).1 (coeFn_extendByZeroLpₗᵢ ℝ hH.nullMeasurableSet hsub (W1p.gradient u))
  rw [← integral_indicator hH, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      (hx (by simp)).elim]
  apply integral_congr_ae
  filter_upwards [hval, hgrad] with x h1 h2
  rw [Sobolev1JetLp.candidateWeakFDeriv_apply, Sobolev1JetLp.value_extendByZeroₗᵢ,
    Sobolev1JetLp.gradient_extendByZeroₗᵢ, ← W1p.value_coe, ← W1p.gradient_coe]
  rw [h1 (by simp), h2 (by simp), (hφ.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  by_cases hx : x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, mul_zero, inner_zero_right, add_zero]


theorem halfSpaceTrace_zero_of_ae_value_gradient {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (up : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) p)
    (uq : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) q)
    (hv : W1p.value up =ᵐ[volume.restrict (normalHalfSpace (E := E) a : Set _)] W1p.value uq)
    (hg : W1p.gradient up =ᵐ[volume.restrict (normalHalfSpace (E := E) a : Set _)] W1p.gradient uq)
    (hz : W1p.halfSpaceTrace hp a up = 0) : W1p.halfSpaceTrace hq a uq = 0 := by
  apply (W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero hq a uq).mp
  rw [mem_w1pSubmodule_iff]
  intro φ v
  rw [setIntegral_extendByZeroₗᵢ_eq]
  have h := (W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero hp a up).mpr hz
  rw [mem_w1pSubmodule_iff] at h
  have hh := h φ v
  rw [setIntegral_extendByZeroₗᵢ_eq] at hh
  have heq : (∫ x in normalHalfSpace (E := E) a,
        (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x v * W1p.value uq x +
          φ x * ⟪v, W1p.gradient uq x⟫_ℝ)) =
      ∫ x in normalHalfSpace (E := E) a,
        (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x v * W1p.value up x +
          φ x * ⟪v, W1p.gradient up x⟫_ℝ) := by
    apply integral_congr_ae
    filter_upwards [hv, hg] with x hvx hgx
    rw [hvx, hgx]
  exact heq.trans hh

theorem halfSpaceTrace_zero_of_ae_value {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (up : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) p)
    (uq : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) q)
    (hv : W1p.value up =ᵐ[volume.restrict (normalHalfSpace (E := E) a : Set _)] W1p.value uq)
    (hz : W1p.halfSpaceTrace hp a up = 0) : W1p.halfSpaceTrace hq a uq = 0 := by
  apply halfSpaceTrace_zero_of_ae_value_gradient hp hq a up uq hv ?_ hz
  have h := ((W1p.hasWeakFDerivOn up).congr_ae hv).ae_eq (W1p.hasWeakFDerivOn uq)
  filter_upwards [h] with x hx
  apply ext_inner_right ℝ
  intro v
  exact congrArg (fun f : WithLp 2 (ℝ × E) →L[ℝ] ℝ => f v) hx

#print axioms halfSpaceTrace_zero_of_ae_value_gradient
#print axioms halfSpaceTrace_zero_of_ae_value
end TauCeti
