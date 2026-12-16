import WolffGlobalScaledDivergence
import TauCeti.Analysis.Sobolev.Leibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The removed exponential and wavelength factor of the physical flux. -/
def physicalWolffFluxWeight (p h : ℝ) (x : E) : ℝ :=
  h ^ (1-p) * Real.exp ((p-1) * x 0 / h)

/-- The physical exponential-weighted flux in adapted coordinates has the
displayed weak directional derivatives. Their sum, after scalar
normalization, is the Sobolev graph postprocessor. -/
theorem physicalAfterFlux_ae_of_weak_piola
    {Ω : Opens E} (p h κ : ℝ) (hh : 0 < h) (γ : E → ℝ)
    (u : ChartVector Ω 3) (W : E → E)
    (hu : ∀ i, (Wkp.value 3 (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      fun x => W x i) :
    ∃ D : Fin 2 → E → ℝ,
      (∀ i, HasWeakLineDerivOn (volume : Measure E) Ω
        (fun x => physicalWolffFluxWeight p h x * W x i) (D i) (chartAxis i)) ∧
      physicalAfterFlux h p (fun ij _ => if ij.1 = ij.2 then 1 else 0)
        (fun x => (κ * γ x)⁻¹) u =ᵐ[(volume : Measure E).restrict Ω]
        fun x => (h ^ p * Real.exp (-((p - 1) * x 0 / h)) / (κ * γ x)) * ∑ i, D i x := by
  let A := physicalWolffFluxWeight p h
  have hA : ContDiff ℝ ∞ A := by
    have he : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x 0) := by
      change ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E → ℝ)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => Real.exp ((p - 1) * x 0 / h)) :=
      ((contDiff_const.mul he).div_const h).exp
    exact contDiff_const.mul hExp
  let D (i : Fin 2) (x : E) :=
    A x * chartDirectionalRead 2 (chartAxis i) (u i) x + fderiv ℝ A x (chartAxis i) * W x i
  refine ⟨D, ?_, ?_⟩
  · intro i
    have hd := (chartDirectionalL_value_ae 2 (chartAxis i) (u i))
    have hw := ((sobolevDirectionalL_weak 2 (chartAxis i) (u i)).congr_ae (hu i)).congr_ae_deriv hd
    simpa only [D, A, smul_eq_mul] using hw.contDiff_smul hA
  have hDA (x : E) (i : Fin 2) : fderiv ℝ A x (chartAxis i) =
      if i = 0 then A x * ((p-1)/h) else 0 := by
    let e := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    have he : HasFDerivAt A ((A x * ((p-1)/h)) • e) x := by
      have hd := (((e.hasFDerivAt (x := x)).const_mul ((p-1)/h)).exp).const_mul (h ^ (1-p))
      have hf : (fun y => h ^ (1-p) * Real.exp (((p-1)/h) * e y)) = A := by
        funext y
        unfold A physicalWolffFluxWeight
        rw [div_mul_eq_mul_div]
        rfl
      rw [← hf]
      simpa only [hf, A, physicalWolffFluxWeight, smul_smul, mul_assoc, div_mul_eq_mul_div] using hd
    rw [he.fderiv]
    change A x * ((p-1)/h) * (chartAxis i) 0 = _
    simp only [chartAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single, WithLp.ofLp_toLp, Pi.single_apply]
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, Ne.symm hi]
  filter_upwards [hu 0] with x hx
  have hframe (i : Fin 2) :
      (∑ j, (if i = j then (1 : ℝ) else 0) * chartDirectionalRead 2 (chartAxis j) (u i) x) =
        chartDirectionalRead 2 (chartAxis i) (u i) x := by
    simp [ite_mul]
  have hsum : (∑ i, D i x) = A x * (∑ i, chartDirectionalRead 2 (chartAxis i) (u i) x) +
      A x * ((p-1)/h) * W x 0 := by
    simp only [D, hDA, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  have hframe' : (∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) *
      chartDirectionalRead 2 (chartAxis j) (u i) x) =
      ∑ i, chartDirectionalRead 2 (chartAxis i) (u i) x :=
    Finset.sum_congr rfl fun i _ => hframe i
  have hpow : h ^ (1-p) = h * (h ^ p)⁻¹ := by
    rw [show 1-p = 1 + (-p) by ring, Real.rpow_add hh, Real.rpow_one, Real.rpow_neg hh.le]
  rw [hsum, physicalAfterFlux, hx, hframe']
  unfold A physicalWolffFluxWeight
  rw [hpow, Real.exp_neg]
  have hE := Real.exp_ne_zero ((p-1) * x 0 / h)
  have hP := (Real.rpow_pos_of_pos hh p).ne'
  rw [div_eq_mul_inv]
  field_simp [hh.ne', hE, hP]
  ring

#print axioms physicalAfterFlux_ae_of_weak_piola
end PLaplaceGenus.Wolff
