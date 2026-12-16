import WolffZeroExtendedMixedData
import WolffDistributionWeakEquation
import WolffDriftEnergy
import WolffInteriorDriftH4

noncomputable section

set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal ContDiff Gradient InnerProductSpace BigOperators Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem drift_coordinateDivergence_eq_trace {b : E → E} {x : E}
    (hb : DifferentiableAt ℝ b x) :
    coordinateDivergence b x = LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap := by
  rw [coordinateDivergence_eq_sum, LinearMap.trace_eq_matrix_trace ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (π ∘ b) x (e i) = (fderiv ℝ b x (e i)) i
  rw [(π.hasFDerivAt.comp x hb.hasFDerivAt).fderiv]
  rfl

private theorem memLp_fluxOfComponents_of_memLp {μ : Measure E} {S : Fin 2 → E → ℝ}
    (hS : ∀ i, MemLp (S i) 2 μ) : MemLp (fluxOfComponents S) 2 μ := by
  refine memLp_finsetSum Finset.univ fun i _ => ?_
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)
  have hL := L.lipschitzWith.comp_memLp (by simp : L 0 = 0) (hS i)
  change MemLp (fun x => S i x • e i) 2 μ
  exact hL

/-- Convert the exact chart distributional equation with drift and mass
into its signed weak energy equation once the quantitative H¹ witness is
available. The scalar forcing for the energy sign is the negative of the
distributional forcing. -/
theorem hasWeakDriftEquation_of_dilatedDistribution
    {Ω V : Opens E} (hV : V ≤ Ω)
    {Aₜ : E → G →L[ℝ] E} (hA : ContDiff ℝ ∞ Aₜ)
    {b : E → E} {c w H : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hW : MemLp w 2 ((volume : Measure E).restrict Ω))
    (hH : MemLp H 2 ((volume : Measure E).restrict Ω))
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift)
    (hD₀ : ∀ x ∈ (Ω : Set E), |coordinateDivergence b x - c x| ≤ Czero)
    (hD₁ : ∀ i : Fin 2, ∀ x ∈ (Ω : Set E), |b x i| ≤ Cdrift)
    (hEquation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
      (∫ x in (Ω : Set E), w x * divergenceTestExpression Aₜ b c φ x) =
        ∫ x in (Ω : Set E), H x * φ x)
    (hcoeff : MemLp (fun x => energyIntegrand
      (fun i j => transposeTestCoefficient Aₜ i j x) 0 0) ⊤ ((volume : Measure E).restrict V))
    {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ j x, x ∈ V → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
      ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M)
    (hC : ∀ x ∈ V, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
      ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M)
    (u : W1p (volume : Measure E) V 2)
    (hu : (W1p.value u : E → ℝ) =ᵐ[(volume : Measure E).restrict V] w)
    (Hᵥ : Lp ℝ 2 ((volume : Measure E).restrict V))
    (hHᵥ : (Hᵥ : E → ℝ) =ᵐ[(volume : Measure E).restrict V] H) :
    HasWeakDriftEquation (fun x i j => transposeTestCoefficient Aₜ i j x) b c u (-Hᵥ) := by
  classical
  let ν := (volume : Measure E).restrict V
  let a (x : E) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => transposeTestCoefficient Aₜ i j x
  let w₀ := (Ω : Set E).indicator w
  let F₀ := (Ω : Set E).indicator (fun x => H x + (coordinateDivergence b x - c x) * w x)
  let S (i : Fin 2) := (Ω : Set E).indicator (fun x => -(b x i) * w x)
  obtain ⟨_, F, Q, _, hF, hQ, _, _, _⟩ :=
    exists_L2_zeroExtendedMixedData hb hc.continuous hW hH Czero Cdrift hZero hDrift hD₀ hD₁
  have hF₀ : MemLp F₀ 2 ν := ((Lp.memLp F).ae_eq hF).mono_measure Measure.restrict_le_self
  have hS (i : Fin 2) : MemLp (S i) 2 ν :=
    ((Lp.memLp (Q i)).ae_eq (hQ i)).mono_measure Measure.restrict_le_self
  have hMem : ∀ᵐ x ∂ν, x ∈ (Ω : Set E) :=
    (ae_restrict_mem V.isOpen.measurableSet).mono fun _ hx => hV hx
  have hu₀ : (W1p.value u : E → ℝ) =ᵐ[ν] w₀ := by
    filter_upwards [hu, hMem] with x hx hΩ
    dsimp only [w₀]
    rw [indicator_of_mem hΩ, hx]
  have hFread : (fun x => -F₀ x) =ᵐ[ν]
      (fun x => -(Hᵥ x + (LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap - c x) *
        W1p.value u x)) := by
    filter_upwards [hu, hHᵥ, hMem] with x hx hHx hΩ
    dsimp only [F₀]
    rw [indicator_of_mem hΩ, hx, hHx, drift_coordinateDivergence_eq_trace
      (hb.differentiable (by simp) x)]
  have hSread : (fun x => -fluxOfComponents S x) =ᵐ[ν]
      fun x => W1p.value u x • b x := by
    filter_upwards [hu, hMem] with x hx hΩ
    ext i
    simp [S, hΩ, hx, mul_comm]
  have hEqMix (v : W1p0 (volume : Measure E) V 2) :
      energyFormH1 a 0 0 u v.val =
        (∫ x in V, -(Hᵥ x + (LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap - c x) *
          W1p.value u x) * W1p.value v.val x) -
        ∫ x in V, ⟪W1p.value u x • b x, W1p.gradient v.val x⟫_ℝ := by
    have hRaw := energyFormH1_eq_mixed_of_distribution hV (contDiff_transposeTestCoefficient hA)
      hcoeff u hu₀ hF₀ (memLp_fluxOfComponents_of_memLp hS)
      (fun φ => divergenceTestEquation_to_mollifiedFormat hA hb hc hW hH hEquation
        φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset) v
    refine hRaw.trans (congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_))
    · exact hFread.mono fun x hx => congrArg (· * W1p.value v.val x) hx
    · exact hSread.mono fun x hx => congrArg (fun y => ⟪y, W1p.gradient v.val x⟫_ℝ) hx
  have hFmem : MemLp (fun x => -Hᵥ x + ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x)
      2 ν := by
    let F : Wkp (volume : Measure E) V 2 0 := -Hᵥ
    obtain ⟨P, hP, _⟩ := exists_principal_datum_norm hb hc hM hB hC 0 (by norm_num) F u
    rw [Wkp.firstOrder_zero, Wkp.value_zero] at hP
    exact (Lp.memLp (Wkp.value 0 P)).ae_eq (hP.trans
      ((Lp.coeFn_neg Hᵥ).mono fun x hx => by
        change (F : E → ℝ) x = -(Hᵥ x) at hx
        simp only [Wkp.value_zero, hx]))
  intro v
  have hEnergy := energyFormH1_eq_scalar_of_mixed_drift hcoeff u Hᵥ (hb.of_le (by simp))
    hFmem (hF₀.neg.ae_eq hFread) hEqMix v
  refine hEnergy.trans (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_neg Hᵥ] with x hx
  change (-(Hᵥ x) + _ + _) * _ = _
  rw [hx]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasWeakDriftEquation_of_dilatedDistribution
