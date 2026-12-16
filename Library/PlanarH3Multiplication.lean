module

public import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Euclidean.Plane
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Wkp.LinearIsometry
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
public import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
public import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.LinearIsometry
public import SobolevH3Algebra
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

public section

noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 15000
open Filter Function Set Metric MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
namespace PLaplaceGenus
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Open Euclidean half-ball with the specified positive normal coordinate. -/
@[expose] def coordinateHalfBall (k : Fin 2) (r : ℝ) : Opens E :=
  ⟨ball 0 r ∩ {x | 0 < x k}, isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_apply k |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))))⟩

@[simp]
theorem coe_coordinateHalfBall (k : Fin 2) (r : ℝ) :
    (coordinateHalfBall k r : Set E) = ball 0 r ∩ {x | 0 < x k} := rfl

theorem exists_model_flatHalfBall (k : Fin 2) (r : ℝ) :
    ∃ (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)) (L : ℝ≥0),
      (e '' (coordinateHalfBall k r : Set E)).IsLipschitzDomainWith L := by
  let Ω : Opens E := coordinateHalfBall k r
  let z := Complex.orthonormalBasisOneI.repr.symm
  let e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) := z.trans
    (if k = 0 then Complex.equivRealProdL2 else Complex.equivRealProdL2Swap)
  have hfst (x : E) : (e x).fst = x k := by
    fin_cases k <;>
      simp [e, z, Complex.equivRealProdL2_apply, Complex.equivRealProdL2Swap_apply,
        Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re, Complex.mul_im]
  have he (x : E) : e x ∈ halfDisc r ↔ x ∈ Ω := by
    rw [mem_halfDisc, e.norm_map, hfst]
    change (‖x‖ < r ∧ 0 < x k) ↔ x ∈ ball (0 : E) r ∩ {x | 0 < x k}
    rw [mem_inter_iff, mem_ball_zero_iff]
    rfl
  have himg : e '' (Ω : Set E) = (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).2 hx
    · intro hy
      refine ⟨e.symm y, (he (e.symm y)).1 ?_, e.apply_symm_apply y⟩
      rwa [e.apply_symm_apply]
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_halfDisc r
  have hLip : (e '' (Ω : Set E)).IsLipschitzDomainWith L := himg.symm ▸ hL
  exact ⟨e, L, hLip⟩
#print axioms exists_model_flatHalfBall
end PLaplaceGenus

end

noncomputable section
set_option maxHeartbeats 800000
open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal ContDiff Topology
namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "F" => ℝ

/-- Smooth ambient representatives are dense on isometric copies of bounded Lipschitz domains. -/
theorem dense_planar_smooth_wkp_of_isometric_lipschitz (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × F))
    {Ω : Opens E} {L : ℝ≥0} (hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set E)) (k : ℕ) :
    Dense {u : Wkp volume Ω 2 k | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (Wkp.value k u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f} := by
  let W : Opens (WithLp 2 (ℝ × F)) := ⟨e '' (Ω : Set E),
    ((isLipschitzDomainWith_iff _ _).1 hΩ).1⟩
  have hUW : (Ω : Set E) = e ⁻¹' W := (e.toEquiv.preimage_image _).symm
  have hbW : Bornology.IsBounded (W : Set (WithLp 2 (ℝ × F))) := e.lipschitzWith.isBounded_image hb
  let T := Wkp.compLinearIsometryEquiv (p := 2) e.measurePreserving hUW k
  have hd := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (p := 2) (by norm_num) hΩ hbW k
  have hdT : DenseRange (fun φ => T (Wkp.restrictL (le_top : W ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ))) :=
    T.surjective.denseRange.comp hd T.continuous
  apply hdT.mono
  rintro _ ⟨φ, rfl⟩
  refine ⟨fun x => φ (e x), φ.contDiff.comp e.contDiff, ?_⟩
  have hR := Wkp.value_restrictL_ae (mu := volume) (p := 2) (le_top : W ≤ ⊤) k
    (Wkp.ofTestFunctionₗ k φ)
  have hφ : (Wkp.value k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ) : _ → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × F))).restrict W] φ := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact ae_restrict_of_ae (by simpa using testFunctionLp_apply_ae (mu := volume) 2 φ)
  have hp := (hUW ▸ e.measurePreserving.restrict_preimage W.isOpen.measurableSet).quasiMeasurePreserving
  filter_upwards [Wkp.value_compLinearIsometryEquiv_ae (p := 2) e.measurePreserving hUW k (Wkp.restrictL (le_top : W ≤ ⊤) k (Wkp.ofTestFunctionₗ k φ)),
    hp.ae hR, hp.ae hφ] with x hx hy hz
  exact hx.trans (hy.trans hz)

#print axioms dense_planar_smooth_wkp_of_isometric_lipschitz
end PLaplaceGenus

end

noncomputable section

open ContinuousLinearMap Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- This is the contraction used in Tau Ceti's Wkp.LineDeriv, with its operator norm retained.
private def contractGradientL (v : E) : (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : E →L[ℝ] E => ContinuousLinearMap.adjoint A v
        map_add' := fun A B => by simp
        map_smul' := fun c A => by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractGradientL v j)

private theorem norm_contractGradientL_le (v : E) (j : ℕ) :
    ‖contractGradientL v j‖ ≤ ‖v‖ := by
  induction j with
  | zero =>
    refine opNorm_le_bound _ (norm_nonneg _) fun A => ?_
    change ‖ContinuousLinearMap.adjoint A v‖ ≤ ‖v‖ * ‖A‖
    rw [mul_comm, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]
    exact le_opNorm _ _
  | succ j h =>
    refine opNorm_le_bound _ (norm_nonneg _) fun A => ?_
    change ‖(contractGradientL v j).comp A‖ ≤ ‖v‖ * ‖A‖
    exact ((contractGradientL v j).opNorm_comp_le A).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem exists_sobolev_lineDeriv_highest_norm (v : E) :
    ∀ (k : ℕ) (u : Wkp μ Ω 2 (k + 2)), ∃ d : Wkp μ Ω 2 (k + 1),
      HasWeakLineDerivOn μ Ω (Wkp.value (k + 2) u) (Wkp.value (k + 1) d) v ∧
      Wkp.iteratedGradient k d = (contractGradientL v k).compLp (Wkp.iteratedGradient (k + 1) u) ∧
      ‖d‖ ≤ ‖v‖ * ‖u‖
  | 0, u => by
    let w := Wkp.lowerOrder 1 u
    let g := (contractGradientL v 0).compLp (Wkp.iteratedGradient 1 u)
    let f := (innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w)
    have hd : HasWeakFDerivOn μ Ω f (fun x => innerSL ℝ (g x)) := by
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
      · exact Filter.EventuallyEq.symm ((innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w))
      · filter_upwards [(contractGradientL v 0).coeFn_compLp (Wkp.iteratedGradient 1 u)] with x hx
        ext y
        rw [show g x = _ from hx, innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact (ContinuousLinearMap.adjoint_inner_left _ y v).symm
    let d : Wkp μ Ω 2 1 := W1p.mk f g hd
    have hv : W1p.value d = f := W1p.value_mk f g hd
    have hg : W1p.gradient d = g := W1p.gradient_mk f g hd
    refine ⟨d, ?_, (Wkp.iteratedGradient_zero d).trans hg, ?_⟩
    · change HasWeakLineDerivOn μ Ω (Wkp.value 2 u) (Wkp.value 1 d) v
      rw [Wkp.value_one, hv, Wkp.value_succ]
      refine ((Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v).congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w)] with x hx
      rw [show f x = _ from hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    · change ‖d‖ ≤ ‖v‖ * ‖u‖
      have hF : ‖f‖ ≤ ‖v‖ * ‖w‖ := by
        refine ((innerSL ℝ v).norm_compLp_le _).trans ?_
        rw [innerSL_apply_norm]
        gcongr
        exact Wkp.norm_iteratedGradient_le 0 w
      have hG : ‖g‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient 1 u‖ :=
        ((contractGradientL v 0).norm_compLp_le _).trans
          (mul_le_mul_of_nonneg_right (norm_contractGradientL_le v 0) (norm_nonneg _))
      have hD := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 d
      rw [Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, hv, hg] at hD
      have hU := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hU, mul_add, ← mul_pow, ← mul_pow, hD]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hF 2)
        (pow_le_pow_left₀ (norm_nonneg _) hG 2)
  | k + 1, u => by
    let w := Wkp.lowerOrder (k + 2) u
    obtain ⟨d, hd, hdg, hdN⟩ := exists_sobolev_lineDeriv_highest_norm v k w
    let g := (contractGradientL v (k + 1)).compLp (Wkp.iteratedGradient (k + 2) u)
    have hD : HasWeakFDerivOn μ Ω (Wkp.iteratedGradient k d) g := by
      rw [hdg]
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
        (contractGradientL v k)).congr_ae ?_).congr_ae_deriv ?_
      · exact Filter.EventuallyEq.symm ((contractGradientL v k).coeFn_compLp (Wkp.iteratedGradient (k + 1) w))
      · filter_upwards [(contractGradientL v (k + 1)).coeFn_compLp (Wkp.iteratedGradient (k + 2) u)]
          with x hx
        exact hx.symm
    let D := Wkp.mk k d g hD
    refine ⟨D, ?_, Wkp.iteratedGradient_mk k d g hD, ?_⟩
    · rw [Wkp.value_mk, Wkp.value_succ]
      exact hd
    · have hG : ‖g‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient (k + 2) u‖ :=
        ((contractGradientL v (k + 1)).norm_compLp_le _).trans
          (mul_le_mul_of_nonneg_right (norm_contractGradientL_le v (k + 1)) (norm_nonneg _))
      have hD' := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) D
      rw [show Wkp.lowerOrder (k + 1) D = d from Wkp.lowerOrder_mk k d g hD,
        Wkp.iteratedGradient_mk k d g hD] at hD'
      have hU := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 2) u
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hU, mul_add, ← mul_pow, ← mul_pow, hD']
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hdN 2)
        (pow_le_pow_left₀ (norm_nonneg _) hG 2)

/-- A weak directional derivative is bounded in the preceding Sobolev
graph norm by the length of the direction. -/
private theorem exists_sobolev_lineDeriv_norm :
    ∀ (k : ℕ) (u : Wkp μ Ω 2 (k + 1)) (v : E), ∃ d : Wkp μ Ω 2 k,
      HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) u) (Wkp.value k d) v ∧ ‖d‖ ≤ ‖v‖ * ‖u‖
  | 0, u, v => by
    let d := (innerSL ℝ v).compLp (Wkp.iteratedGradient 0 u)
    refine ⟨d, ?_, ?_⟩
    · rw [Wkp.value_zero]
      refine ((Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v).congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 u)] with x hx
      rw [show d x = _ from hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    · refine ((innerSL ℝ v).norm_compLp_le _).trans ?_
      rw [innerSL_apply_norm]
      gcongr
      exact Wkp.norm_iteratedGradient_le 0 u
  | k + 1, u, v => (exists_sobolev_lineDeriv_highest_norm v k u).imp
    (fun _ h => ⟨h.1, h.2.2⟩)

#print axioms exists_sobolev_lineDeriv_norm
end PLaplaceGenus.Wolff

end

noncomputable section
set_option maxHeartbeats 4000000
open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology InnerProductSpace
namespace PLaplaceGenus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Directional derivative as an Lp-valued continuous linear map. -/
def sobolevDirectionalValueL (k : ℕ) (v : E) : Wkp μ Ω p (k + 1) →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
  ((innerSL ℝ v).compLpL p (μ.restrict Ω)).comp (W1p.gradientL.comp (Wkp.firstOrderL k))

/-- The value of the Sobolev directional derivative is the gradient contracted
with the direction. -/
theorem sobolevDirectionalValue_eq {k : ℕ} (u : Wkp μ Ω p (k + 1)) (v : E)
    (d : Wkp μ Ω p k) (hd : HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) u) (Wkp.value k d) v) :
    Wkp.value k d = sobolevDirectionalValueL k v u := by
  have h1 := (W1p.hasWeakFDerivOn (Wkp.firstOrder k u)).hasWeakLineDerivOn v
  rw [Wkp.value_firstOrder] at h1
  have h2 := hd.ae_eq h1
  apply Lp.ext
  filter_upwards [h2, (innerSL ℝ v).coeFn_compLpL (p := p) (μ := μ.restrict Ω)
    (W1p.gradient (Wkp.firstOrder k u))] with x hx hy
  simp only [sobolevDirectionalValueL, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]
  have hfirst : Wkp.firstOrderL k u = Wkp.firstOrder k u := Wkp.firstOrderL_apply k u
  rw [hfirst, hx, hy, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

/-- The Sobolev directional derivative, constructed at every finite order. -/
noncomputable def sobolevDirectional (k : ℕ) (v : E) (u : Wkp μ Ω p (k + 1)) : Wkp μ Ω p k :=
  (Wkp.exists_hasWeakLineDerivOn_value k u v).choose

theorem sobolevDirectional_weak (k : ℕ) (v : E) (u : Wkp μ Ω p (k + 1)) :
    HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) u) (Wkp.value k (sobolevDirectional k v u)) v :=
  (Wkp.exists_hasWeakLineDerivOn_value k u v).choose_spec

theorem sobolevDirectional_value (k : ℕ) (v : E) (u : Wkp μ Ω p (k + 1)) :
    Wkp.value k (sobolevDirectional k v u) = sobolevDirectionalValueL k v u :=
  sobolevDirectionalValue_eq u v _ (sobolevDirectional_weak k v u)

/-- Differentiation is linear and bounded from W^{k+1,p} to W^{k,p}. -/
def sobolevDirectionalLinear (k : ℕ) (v : E) : Wkp μ Ω p (k + 1) →ₗ[ℝ] Wkp μ Ω p k where
  toFun := sobolevDirectional k v
  map_add' u w := by
    apply Wkp.ext k
    simp only [Wkp.value_add, sobolevDirectional_value, map_add]
  map_smul' c u := by
    apply Wkp.ext k
    simp only [Wkp.value_smul, sobolevDirectional_value, map_smul, RingHom.id_apply]

theorem sobolevDirectionalLinear_continuous (k : ℕ) (v : E) :
    Continuous (sobolevDirectionalLinear (μ := μ) (Ω := Ω) (p := p) k v) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hy
  apply Wkp.ext k
  have h1 := (Wkp.valueL (mu := μ) (Omega := Ω) (p := p) k).continuous.tendsto y |>.comp hy
  have h2 := (sobolevDirectionalValueL (μ := μ) (Ω := Ω) (p := p) k v).continuous.tendsto x |>.comp hu
  have heq : (fun n => Wkp.valueL k (sobolevDirectionalLinear k v (u n))) =
      (fun n => sobolevDirectionalValueL k v (u n)) := by
    funext n
    rw [Wkp.valueL_apply]
    exact sobolevDirectional_value k v (u n)
  change Tendsto (fun n => Wkp.valueL k (sobolevDirectionalLinear k v (u n))) atTop (𝓝 (Wkp.valueL k y)) at h1
  rw [heq] at h1
  rw [← Wkp.valueL_apply]
  exact (tendsto_nhds_unique h1 h2).trans (sobolevDirectional_value k v x).symm

def sobolevDirectionalL (k : ℕ) (v : E) : Wkp μ Ω p (k + 1) →L[ℝ] Wkp μ Ω p k :=
  ⟨sobolevDirectionalLinear k v, sobolevDirectionalLinear_continuous k v⟩

/-- The continuous directional map represents the weak directional derivative. -/
theorem sobolevDirectionalL_weak (k : ℕ) (v : E) (u : Wkp μ Ω p (k + 1)) :
    HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) u)
      (Wkp.value k (sobolevDirectionalL k v u)) v :=
  sobolevDirectional_weak k v u

/-- In the quadratic graph norm the directional map has sharp pointwise bound. -/
theorem sobolevDirectionalL_norm_le (k : ℕ) (v : E) (u : Wkp μ Ω 2 (k + 1)) :
    ‖sobolevDirectionalL k v u‖ ≤ ‖v‖ * ‖u‖ := by
  obtain ⟨d, hd, hnorm⟩ := Wolff.exists_sobolev_lineDeriv_norm k u v
  have heq : sobolevDirectionalL k v u = d := by
    apply Wkp.ext k
    apply Lp.ext
    exact (sobolevDirectional_weak k v u).ae_eq hd
  rw [heq]
  exact hnorm

#print axioms sobolevDirectionalL_norm_le
#print axioms sobolevDirectionalL
#print axioms sobolevDirectional_weak
end PLaplaceGenus

end

noncomputable section
open scoped BigOperators InnerProductSpace
namespace PLaplaceGenus

/-- The norm of a scalar covector is bounded by the sum of its values on an
orthonormal basis. -/
theorem norm_scalar_clm_le_sum_basis {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E)
    (L : E →L[ℝ] ℝ) : ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  intro x
  calc
    ‖L x‖ = ‖∑ i, ⟪b i, x⟫_ℝ • L (b i)‖ := by
      simp_rw [← map_smul]
      rw [← map_sum, b.sum_repr']
    _ ≤ ∑ i, |⟪b i, x⟫_ℝ| * ‖L (b i)‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le Finset.univ
        (fun i => ⟪b i, x⟫_ℝ • L (b i))
    _ ≤ ∑ i, ‖x‖ * ‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) x
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

#print axioms norm_scalar_clm_le_sum_basis
end PLaplaceGenus

end

noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 20000
open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
namespace PLaplaceGenus
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On a planar open set admitting a continuous Sobolev representative, a W³,² function and its two weak first
coordinate derivatives have one common L∞ bound in the W³,² norm. -/
theorem exists_h3_firstDerivative_bound {Ω : Opens E} {α : ℝ≥0}
    (T : Wkp volume Ω 2 2 →L[ℝ] HolderSpace α (closure (Ω : Set E)) ℝ)
    (hT : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Wkp volume Ω 2 3,
      ∀ᵐ x ∂(volume : Measure E).restrict Ω,
        ‖Wkp.value 3 u x‖ ≤ C * ‖u‖ ∧
        ∀ i : Fin 2, ‖Wkp.value 2 (sobolevDirectionalL 2 ((EuclideanSpace.basisFun (Fin 2) ℝ) i) u) x‖ ≤ C * ‖u‖ := by
  have hbound (w : Wkp volume Ω 2 2) : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      ‖Wkp.value 2 w x‖ ≤ ‖T‖ * ‖w‖ := by
    filter_upwards [ae_restrict_of_ae (hT w), ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [← hx hxΩ]
    calc
      ‖T w ⟨x, subset_closure hxΩ⟩‖ ≤ ‖(T w).toBoundedContinuousFunction‖ :=
        by simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
          (T w).toBoundedContinuousFunction.norm_coe_le_norm ⟨x, subset_closure hxΩ⟩
      _ ≤ ‖T w‖ := HolderSpace.norm_toBoundedContinuousFunction_le _
      _ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
  refine ⟨‖T‖, norm_nonneg _, fun u => ?_⟩
  have hv := hbound (Wkp.lowerOrder 2 u)
  have hd (i : Fin 2) := hbound (sobolevDirectionalL 2 ((EuclideanSpace.basisFun (Fin 2) ℝ) i) u)
  have hds : ∀ᵐ x ∂(volume : Measure E).restrict Ω, ∀ i : Fin 2,
      ‖Wkp.value 2 (sobolevDirectionalL 2 ((EuclideanSpace.basisFun (Fin 2) ℝ) i) u) x‖ ≤
        ‖T‖ * ‖sobolevDirectionalL 2 ((EuclideanSpace.basisFun (Fin 2) ℝ) i) u‖ :=
    ae_all_iff.mpr hd
  filter_upwards [hv, hds] with x hx hdx
  refine ⟨?_, fun i => ?_⟩
  · rw [Wkp.value_succ 2 u]
    exact hx.trans (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 2 u) (norm_nonneg _))
  · have hn : ‖sobolevDirectionalL 2 ((EuclideanSpace.basisFun (Fin 2) ℝ) i) u‖ ≤ ‖u‖ := by
      simpa only [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, one_mul] using
        (sobolevDirectionalL_norm_le 2 ((EuclideanSpace.basisFun (Fin 2) ℝ) i) u)
    exact (hdx i).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

#print axioms exists_h3_firstDerivative_bound
end PLaplaceGenus

end

noncomputable section
set_option maxHeartbeats 800000
open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology BigOperators ContDiff
namespace PLaplaceGenus
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The H³ graph norm controls the value and classical first derivative of
any globally smooth representative, almost everywhere on the open set. -/
theorem exists_h3_smooth_C1_bound {Ω : Opens E} {α : ℝ≥0}
    (T : Wkp volume Ω 2 2 →L[ℝ] HolderSpace α (closure (Ω : Set E)) ℝ)
    (hT : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Wkp volume Ω 2 3)
      (f : E → ℝ), ContDiff ℝ ∞ f →
      (Wkp.value 3 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f →
      ∀ᵐ x ∂(volume : Measure E).restrict Ω,
        ‖f x‖ ≤ C * ‖u‖ ∧ ‖fderiv ℝ f x‖ ≤ C * ‖u‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨C, hC, hCbound⟩ := exists_h3_firstDerivative_bound T hT
  refine ⟨2 * C, by positivity, fun u f hf huf => ?_⟩
  have hd (i : Fin 2) : (Wkp.value 2 (sobolevDirectionalL 2 (b i) u) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (fun x => fderiv ℝ f x (b i)) := by
    have hw := (sobolevDirectional_weak 2 (b i) u).congr_ae huf
    have hcont : Continuous (fun x => fderiv ℝ f x (b i)) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hloc : LocallyIntegrableOn (fun x => lineDeriv ℝ f x (b i)) Ω (volume : Measure E) := by
      convert (hcont.locallyIntegrable (μ := (volume : Measure E))).locallyIntegrableOn Ω using 1
      funext x
      exact ((hf.differentiable (by simp) x).lineDeriv_eq_fderiv)
    have hh := hw.ae_eq_lineDeriv hloc (fun x _ => (hf.differentiable (by simp) x).lineDifferentiableAt)
    filter_upwards [hh] with x hx
    exact hx.trans ((hf.differentiable (by simp) x).lineDeriv_eq_fderiv)
  have hda : ∀ᵐ x ∂(volume : Measure E).restrict Ω, ∀ i : Fin 2,
      Wkp.value 2 (sobolevDirectionalL 2 (b i) u) x = fderiv ℝ f x (b i) := ae_all_iff.mpr hd
  filter_upwards [hCbound u, huf, hda] with x hx hval hdx
  refine ⟨?_, ?_⟩
  · rw [← hval]
    nlinarith [norm_nonneg u]
  · have hsum : (∑ i : Fin 2, ‖fderiv ℝ f x (b i)‖) ≤ 2 * (C * ‖u‖) := by
      rw [Fin.sum_univ_two]
      have h0 := hx.2 0
      have h1 := hx.2 1
      rw [hdx 0] at h0
      rw [hdx 1] at h1
      linarith
    calc
      ‖fderiv ℝ f x‖ ≤ ∑ i : Fin 2, ‖fderiv ℝ f x (b i)‖ := norm_scalar_clm_le_sum_basis b _
      _ ≤ 2 * (C * ‖u‖) := hsum
      _ = (2 * C) * ‖u‖ := by ring

#print axioms exists_h3_smooth_C1_bound
end PLaplaceGenus

end

noncomputable section
set_option maxHeartbeats 800000
open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology BigOperators ContDiff
namespace PLaplaceGenus
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Sum of L² norms of all classical derivatives through order three is
bounded by four times the canonical graph norm. -/
theorem h3_derivativeSum_bound {Ω : Opens E}
    (u : Wkp volume Ω 2 3)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (huf : (Wkp.value 3 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f) :
    let ν := (volume : Measure E).restrict Ω
    MemLp (fun x => ∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j f x‖) 2 ν ∧
    lpNorm (fun x => ∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j f x‖) 2 ν ≤ 4 * ‖u‖ := by
  let ν := (volume : Measure E).restrict Ω
  have hf3 : ContDiffOn ℝ 3 f Ω := (hf.of_le (by simp)).contDiffOn
  have hmem (j : ℕ) (hj : j ∈ Finset.range 4) : MemLp (iteratedFDeriv ℝ j f) 2 ν :=
    Wkp.memLp_iteratedFDeriv_of_contDiffOn 3 u hf3 huf j (by have := Finset.mem_range.mp hj; omega)
  have hmemNorm (j : ℕ) (hj : j ∈ Finset.range 4) : MemLp (fun x => ‖iteratedFDeriv ℝ j f x‖) 2 ν :=
    (hmem j hj).norm
  refine ⟨memLp_finsetSum _ hmemNorm, ?_⟩
  have hsum := lpNorm_sum_le (s := Finset.range 4) hmemNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change lpNorm (fun x => ∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j f x‖) 2 ν ≤ _ at hsum
  calc
    _ ≤ ∑ j ∈ Finset.range 4, lpNorm (fun x => ‖iteratedFDeriv ℝ j f x‖) 2 ν := hsum
    _ ≤ ∑ _j ∈ Finset.range 4, ‖u‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [lpNorm_norm (hmem j hj).aestronglyMeasurable]
      exact Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 3 u hf3 huf j (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp

#print axioms h3_derivativeSum_bound
end PLaplaceGenus

end

noncomputable section
open scoped BigOperators
namespace PLaplaceGenus

/-- At order at most three, every Leibniz term has a factor of order at most one. -/
theorem sum_choose_product_le_three (A B : ℕ → ℝ) (P Q : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hAlow : ∀ i ≤ 1, A i ≤ P) (hBlow : ∀ i ≤ 1, B i ≤ Q)
    {n : ℕ} (hn : n ≤ 3) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)) ≤
      8 * (P * (∑ j ∈ Finset.range 4, B j) + Q * (∑ j ∈ Finset.range 4, A j)) := by
  let As := ∑ j ∈ Finset.range 4, A j
  let Bs := ∑ j ∈ Finset.range 4, B j
  have hAs : 0 ≤ As := Finset.sum_nonneg (fun i _ => hA i)
  have hBs : 0 ≤ Bs := Finset.sum_nonneg (fun i _ => hB i)
  have hAmax (i : ℕ) (hi : i ≤ 3) : A i ≤ As :=
    Finset.single_le_sum (fun j _ => hA j) (Finset.mem_range.mpr (by omega))
  have hBmax (i : ℕ) (hi : i ≤ 3) : B i ≤ Bs :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (by omega))
  have hK : 0 ≤ P * Bs + Q * As := add_nonneg (mul_nonneg hP hBs) (mul_nonneg hQ hAs)
  have ht (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      A i * B (n - i) ≤ P * Bs + Q * As := by
    have hi' : i ≤ n := by simpa using hi
    by_cases hilow : i ≤ 1
    · have h := mul_le_mul (hAlow i hilow) (hBmax (n - i) (by omega)) (hB _) hP
      exact h.trans (le_add_of_nonneg_right (mul_nonneg hQ hAs))
    · have hlow : n - i ≤ 1 := by omega
      have h := mul_le_mul (hAmax i (by omega)) (hBlow (n-i) hlow) (hB _) hAs
      have he : As * Q ≤ P * Bs + Q * As := by nlinarith [mul_nonneg hP hBs]
      exact h.trans he
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (P * Bs + Q * As) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (ht i hi) (by positivity : 0 ≤ (n.choose i : ℝ))
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (P * Bs + Q * As) := by rw [Finset.sum_mul]
    _ ≤ 8 * (P * Bs + Q * As) := by
      apply mul_le_mul_of_nonneg_right _ hK
      have hc : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hc]
      interval_cases n <;> norm_num

#print axioms sum_choose_product_le_three
end PLaplaceGenus

end

noncomputable section
open scoped BigOperators ContDiff
namespace PLaplaceGenus

/-- A third-order product derivative needs only C¹ bounds of its factors,
with all other derivatives retained in the right-hand side. -/
theorem norm_iteratedFDeriv_mul_le_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hf0 : ‖f x‖ ≤ P) (hf1 : ‖fderiv ℝ f x‖ ≤ P)
    (hg0 : ‖g x‖ ≤ Q) (hg1 : ‖fderiv ℝ g x‖ ≤ Q)
    {n : ℕ} (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      8 * (P * (∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j g x‖) +
        Q * (∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j f x‖)) := by
  have hm : ‖(ContinuousLinearMap.mul ℝ ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro a
    simp only [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
    intro b
    simp [norm_mul]
  have h := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    hf hg x (by simp : (n : ℕ∞ω) ≤ ∞) hm
  change ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ _ at h
  refine h.trans (sum_choose_product_le_three
    (fun i => ‖iteratedFDeriv ℝ i f x‖) (fun i => ‖iteratedFDeriv ℝ i g x‖) P Q (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hP hQ ?_ ?_ hn)
  · intro i hi
    interval_cases i
    · simpa only [norm_iteratedFDeriv_zero] using hf0
    · simpa only [norm_iteratedFDeriv_one] using hf1
  · intro i hi
    interval_cases i
    · simpa only [norm_iteratedFDeriv_zero] using hg0
    · simpa only [norm_iteratedFDeriv_one] using hg1

#print axioms norm_iteratedFDeriv_mul_le_three
end PLaplaceGenus

end

noncomputable section
set_option maxHeartbeats 1200000
open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology BigOperators ContDiff
namespace PLaplaceGenus
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The exact graph-norm multiplication estimate on ambient smooth functions
on a planar open set with a compact closure and a first-derivative bound. -/
theorem exists_h3_smooth_product_bound {Ω : Opens E}
    (hcompact : IsCompact (closure (Ω : Set E))) {C : ℝ} (hC : 0 ≤ C)
    (hCbound : ∀ (u : Wkp volume Ω 2 3) (f : E → ℝ), ContDiff ℝ ∞ f →
      (Wkp.value 3 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f →
      ∀ᵐ x ∂(volume : Measure E).restrict Ω,
        ‖f x‖ ≤ C * ‖u‖ ∧ ‖fderiv ℝ f x‖ ≤ C * ‖u‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Wkp volume Ω 2 3)
      (f g : E → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (Wkp.value 3 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f →
      (Wkp.value 3 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] g →
      ∃ w : Wkp volume Ω 2 3,
        (Wkp.value 3 w : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (fun x => f x * g x) ∧
        ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  let ν := (volume : Measure E).restrict Ω
  refine ⟨256 * C, by positivity, fun u v f g hf hg huf hvg => ?_⟩
  let A : E → ℝ := fun x => ∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j f x‖
  let B : E → ℝ := fun x => ∑ j ∈ Finset.range 4, ‖iteratedFDeriv ℝ j g x‖
  have hA := h3_derivativeSum_bound u f hf huf
  have hB := h3_derivativeSum_bound v g hg hvg
  change MemLp A 2 ν ∧ lpNorm A 2 ν ≤ 4 * ‖u‖ at hA
  change MemLp B 2 ν ∧ lpNorm B 2 ν ≤ 4 * ‖v‖ at hB
  let P := C * ‖u‖
  let Q := C * ‖v‖
  have hP : 0 ≤ P := mul_nonneg hC (norm_nonneg _)
  have hQ : 0 ≤ Q := mul_nonneg hC (norm_nonneg _)
  let H : E → ℝ := fun x => P * B x + Q * A x
  have hPB : MemLp (fun x => P * B x) 2 ν := hB.1.const_mul P
  have hQA : MemLp (fun x => Q * A x) 2 ν := hA.1.const_mul Q
  have hH : MemLp H 2 ν := hPB.add hQA
  have hHnonneg (x : E) : 0 ≤ H x := by
    exact add_nonneg (mul_nonneg hP (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (mul_nonneg hQ (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hHnorm : lpNorm H 2 ν ≤ 8 * C * ‖u‖ * ‖v‖ := by
    have h := lpNorm_add_le hPB (g := fun x => Q * A x) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    change lpNorm H 2 ν ≤ lpNorm (P • B) 2 ν + lpNorm (Q • A) 2 ν at h
    rw [lpNorm_const_smul, lpNorm_const_smul] at h
    simp only [coe_nnNorm, Real.norm_of_nonneg hP, Real.norm_of_nonneg hQ] at h
    have hm := add_le_add (mul_le_mul_of_nonneg_left hB.2 hP) (mul_le_mul_of_nonneg_left hA.2 hQ)
    dsimp [P, Q] at h hm
    nlinarith
  have hfg : ContDiff ℝ ∞ (fun x => f x * g x) := hf.mul hg
  have hd (n : ℕ) (hn : n ≤ 3) :
      lpNorm (iteratedFDeriv ℝ n (fun x => f x * g x)) 2 ν ≤ 64 * C * ‖u‖ * ‖v‖ := by
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ n (fun x => f x * g x)) ν :=
      (hfg.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).aestronglyMeasurable
    have hpt : ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 8 * ‖H x‖ := by
      filter_upwards [hCbound u f hf huf, hCbound v g hg hvg] with x hfx hgx
      rw [Real.norm_of_nonneg (hHnonneg x)]
      exact norm_iteratedFDeriv_mul_le_three f g hf hg x P Q hP hQ hfx.1 hfx.2 hgx.1 hgx.2 hn
    have hl := lpNorm_le_mul_lpNorm_of_ae_le_mul hmeas hH hpt
    have hh := mul_le_mul_of_nonneg_left hHnorm (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) 3 isOpen_univ
      ((hfg.of_le (by simp)).contDiffOn) hcompact
      subset_closure (subset_univ _)
  refine ⟨w, hw, ?_⟩
  have hwNorm := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 3 w
    ((hfg.of_le (by simp)).contDiffOn) hw
  calc
    ‖w‖ ≤ ∑ n ∈ Finset.range 4, lpNorm (iteratedFDeriv ℝ n (fun x => f x * g x)) 2 ν := hwNorm
    _ ≤ ∑ _n ∈ Finset.range 4, (64 * C * ‖u‖ * ‖v‖) := by
      apply Finset.sum_le_sum
      intro n hn
      exact hd n (by have := Finset.mem_range.mp hn; omega)
    _ = (256 * C) * ‖u‖ * ‖v‖ := by simp; ring

#print axioms exists_h3_smooth_product_bound
end PLaplaceGenus

end

noncomputable section
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 25000
open Filter Set Metric MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem exists_planar_morrey_of_model {Ω : Opens E}
    (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)) {L : ℝ≥0}
    (hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith L)
    (hB : Bornology.IsBounded (Ω : Set E)) :
    ∃ T : Wkp volume Ω 2 2 →L[ℝ]
      HolderSpace (1 - (Module.finrank ℝ E : ℝ≥0) / 4) (closure (Ω : Set E)) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x := by
  have hfin : Module.finrank ℝ E = 2 := by simp
  have hq : (Module.finrank ℝ E : ℝ≥0) < 4 := by rw [hfin]; norm_num
  have hq₁ : (2 : ℝ≥0∞)⁻¹ ≤ (4 : ℝ≥0∞)⁻¹ + 1 * (Module.finrank ℝ E : ℝ≥0∞)⁻¹ := by
    rw [hfin, Nat.cast_ofNat, one_mul]
    exact self_le_add_left _ _
  have hq₂ : (4 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by norm_num)
  exact Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith_image
    (p := 2) (q := 4) e hΩ hB 1 hq
    (by simpa only [ENNReal.coe_ofNat, Nat.cast_one] using hq₁)
    (by simpa only [ENNReal.coe_ofNat] using hq₂)

private theorem exists_planar_H3_smooth_bound_of_model {Ω : Opens E}
    (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)) {L : ℝ≥0}
    (hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith L)
    (hB : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Wkp volume Ω 2 3)
      (f g : E → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (Wkp.value 3 u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f →
      (Wkp.value 3 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] g →
      ∃ w : Wkp volume Ω 2 3,
        (Wkp.value 3 w : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] (fun x => f x * g x) ∧
        ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨T, hT⟩ := exists_planar_morrey_of_model e hΩ hB
  obtain ⟨C, hC, hCB⟩ := exists_h3_smooth_C1_bound T hT
  exact exists_h3_smooth_product_bound hB.isCompact_closure hC hCB

/-- The Sobolev product on a bounded planar open set with an isometric
Lipschitz model is bounded in the canonical graph norm. -/
theorem exists_planar_H3_mul_of_model {Ω : Opens E}
    (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)) {L : ℝ≥0}
    (hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith L)
    (hB : Bornology.IsBounded (Ω : Set E)) :
    HasH3Mul Ω :=
  HasH3Mul.of_smooth_bound hB.isCompact_closure
    (dense_planar_smooth_wkp_of_isometric_lipschitz e hΩ hB 3)
    (exists_planar_H3_smooth_bound_of_model e hΩ hB)

/-- Bounded multiplication on the canonical Sobolev H³ graph space of a planar ball. -/
theorem exists_ball_H3_mul (c : E) {r : ℝ} (hr : 0 < r) :
    let Ω : Opens E := ⟨ball c r, isOpen_ball⟩
    HasH3Mul Ω := by
  intro Ω
  let e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
    Complex.orthonormalBasisOneI.repr.symm.trans Complex.equivRealProdL2
  have hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith 1 := by
    change (e '' ball c r).IsLipschitzDomainWith 1
    rw [e.image_ball]
    exact isLipschitzDomainWith_ball (e c) hr one_pos
  exact exists_planar_H3_mul_of_model (Ω := Ω) e hΩ isBounded_ball

/-- Bounded multiplication on the canonical Sobolev H³ graph space of a planar half-ball. -/
theorem exists_flatHalfBall_H3_mul (k : Fin 2) {r : ℝ} :
    let Ω : Opens E := coordinateHalfBall k r
    HasH3Mul Ω := by
  intro Ω
  obtain ⟨e, L, hLip⟩ := exists_model_flatHalfBall k r
  have hB : Bornology.IsBounded (Ω : Set E) := by
    change Bornology.IsBounded (coordinateHalfBall k r : Set E)
    rw [coe_coordinateHalfBall]
    exact (isBounded_ball : Bornology.IsBounded (ball (0 : E) r)).subset inter_subset_left
  exact exists_planar_H3_mul_of_model (Ω := Ω) e hLip hB

#print axioms exists_planar_H3_mul_of_model
#print axioms exists_ball_H3_mul
#print axioms exists_flatHalfBall_H3_mul
end PLaplaceGenus

end
