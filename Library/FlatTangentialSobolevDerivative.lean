import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Convex.Uniform.Basic
import WeakClusterFilter
import Mathlib.Analysis.InnerProductSpace.Convex

noncomputable section

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Function Filter Set MeasureTheory TopologicalSpace NormedSpace InnerProductSpace
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal InnerProductSpace Distributions Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The zero-Dirichlet Hilbert space is reflexive, including on the unbounded half-space. -/
theorem surjective_inclusionInDoubleDual_W1p0_two (Ω : Opens E) :
    Surjective (inclusionInDoubleDual ℝ (W1p0 volume Ω 2)) :=
  TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- A tangential derivative preserves the zero Dirichlet condition whenever an
elliptic weak solution is posed on a domain invariant under the tangential flow.
The resulting derivative is an actual zero-trace H¹ field, rather than only an L²
directional derivative. -/
theorem exists_zeroTrace_weakTangentialDerivative
    {Ω : Opens E} {w : E} (hΩ : ∀ t : ℝ, MapsTo (· + t • w) Ω Ω)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn (Ω : Set E) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Ω)
    {f : Lp ℝ 2 ((volume : Measure E).restrict (Ω : Set E))} {u : W1p0 volume Ω 2}
    (hu : IsWeakSolutionDirichlet (mu := volume) (Omega := Ω) a 0 0 f u) :
    ∃ v : W1p0 volume Ω 2,
      HasWeakLineDerivOn volume Ω (W1p.value (u : W1p volume Ω 2))
        (W1p.value (v : W1p volume Ω 2)) w := by
  let X := W1p0 volume Ω 2
  let u₁ := (u : W1p volume Ω 2)
  have hrev (t : ℝ) (x : E) (hx : x + t • w ∈ Ω) : x ∈ Ω := by
    simpa [neg_smul, add_assoc] using hΩ (-t) hx
  let g (t : ℝ) : X :=
    ⟨W1p.differenceQuotient le_rfl w t (hΩ t) u₁,
      W1p.differenceQuotient_mem_w1p0Submodule (hΩ t) (hrev t) u.property⟩
  let C := ‖w‖ * ‖W1p.gradient u₁‖ + ‖w‖ * (‖f‖ + K * ‖W1p.gradient u₁‖) / lam
  have hbound (t : ℝ) : ‖g t‖ ≤ C := by
    refine (W1p.norm_le_norm_value_add_norm_gradient ((g t : X) : W1p volume Ω 2)).trans ?_
    exact add_le_add
      (W1p0.norm_value_differenceQuotient_le (by norm_num) (hΩ t) (hrev t) u)
      (ha.norm_gradient_differenceQuotient_le_of_lipschitzOnWith_of_mapsTo hΩ hK hu t)
  obtain ⟨v, l, hl, hl', hv⟩ := exists_weak_tendsto_subfilter_of_reflexive
    (surjective_inclusionInDoubleDual_W1p0_two Ω) (l := 𝓝[≠] (0 : ℝ)) g
    (Eventually.of_forall hbound)
  let : l.NeBot := hl'
  refine ⟨v, hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, ?_, ?_, ?_⟩⟩
  · exact (W1p.hasWeakFDerivOn u₁).locallyIntegrableOn
  · exact (W1p.hasWeakFDerivOn (v : W1p volume Ω 2)).locallyIntegrableOn
  · intro φ
    let φLp := W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)
    let Q : StrongDual ℝ X := dirichletForcing φLp
    let Qw : WeakSpace ℝ X → ℝ := Q ∘ (toWeakSpace ℝ X).symm
    have hQw : Continuous Qw := WeakBilin.eval_continuous (topDualPairing ℝ X).flip Q
    have hpair (z : X) : Q z = ∫ x, (φ : E → ℝ) x * W1p.value (z : W1p volume Ω 2) x := by
      rw [show Q z = dirichletForcing φLp z from rfl, dirichletForcing_apply_eq_setIntegral]
      have h := setIntegral_smul_eq_integral_smul (μ := volume) (w := (W1p.value (z : W1p volume Ω 2) : E → ℝ)) φ
      simp only [smul_eq_mul] at h
      rw [← h]
      apply integral_congr_ae
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
      change φLp x = φ x at hx
      rw [hx]
    have hQg (t : ℝ) : Q (g t) =
        ∫ x, t⁻¹ * (W1p.value u₁ (x + t • w) - W1p.value u₁ x) * φ x := by
      rw [hpair]
      let F (x : E) := t⁻¹ * (W1p.value u₁ (x + t • w) - W1p.value u₁ x) * φ x
      have hF : ∫ x, F x = ∫ x in Ω, F x := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (φ.tsupport_subset hh))
        simp [F, hz]
      change _ = ∫ x, F x
      rw [hF]
      have h := setIntegral_smul_eq_integral_smul (μ := volume) (w := (W1p.value ((g t : X) : W1p volume Ω 2) : E → ℝ)) φ
      simp only [smul_eq_mul] at h
      rw [← h]
      apply integral_congr_ae
      filter_upwards [W1p.value_differenceQuotient_ae le_rfl w t (hΩ t) u₁] with x hx
      change φ x * W1p.value (W1p.differenceQuotient le_rfl w t (hΩ t) u₁) x = F x
      rw [hx]
      exact mul_comm _ _
    have hqLim : Tendsto (fun t => Q (g t)) l (𝓝 (Q v)) := by
      have ht := (hQw.tendsto (toWeakSpace ℝ X v)).comp hv
      change Tendsto (Qw ∘ ((toWeakSpace ℝ X) ∘ g)) l (𝓝 (Qw (toWeakSpace ℝ X v))) at ht
      simpa only [Qw, Function.comp_def, LinearEquiv.symm_apply_apply] using ht
    have hWeak := (integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul
      (W1p.hasWeakFDerivOn u₁).locallyIntegrableOn φ w).mono_left hl
    have he : Q v = -∫ x, lineDeriv ℝ (φ : E → ℝ) x w * W1p.value u₁ x :=
      tendsto_nhds_unique (by simpa only [hQg] using hqLim) hWeak
    have h := congrArg Neg.neg he
    rw [hpair] at h
    simpa [smul_eq_mul, neg_neg] using h.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_zeroTrace_weakTangentialDerivative
