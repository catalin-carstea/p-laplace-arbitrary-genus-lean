import Proof.PeriodRayAdjustment
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PLaplaceGenus

/-- Localized positive amplitudes on disjoint aligned arcs can prescribe
all periods simultaneously if their rays positively span the plane. -/
theorem exists_prescribed_periods_of_rayPatches
    {K ι A : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype ι] [Fintype A]
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] (D : ι → C(K, ℂ))
    (ρ : ι × A → C(K, ℝ)) (d : ι → C(K, ℝ)) (ray : A → ℂ)
    (hspan : ∀ z : ℂ, ∃ b : A → ℝ, (∀ a, 0 ≤ b a) ∧
      (∑ a, (b a : ℂ) * ray a) = z)
    (hρ : ∀ k x, 0 ≤ ρ k x) (hd : ∀ i x, 0 ≤ d i x)
    (x₀ : ι × A → K) (hx : ∀ k, x₀ k ∈ (μ k.1).support)
    (hρx : ∀ k, 0 < ρ k (x₀ k)) (hdx : ∀ k, 0 < d k.1 (x₀ k))
    (hAlign : ∀ k x, ρ k x ≠ 0 → D k.1 x = (d k.1 x : ℂ) * ray k.2)
    (hsep : ∀ k j, j ≠ k.1 → ∀ᵐ x ∂μ j, ρ k x = 0)
    (hdisj : ∀ x, Pairwise (fun k l => ρ k x = 0 ∨ ρ l x = 0))
    (target : ι → ℂ) :
    ∃ R : C(K, ℝ), ∀ j, (∫ x, (Real.exp (R x) : ℂ) * D j x ∂μ j) = target j := by
  classical
  let p (j : ι) := ∫ x, D j x ∂μ j
  choose b hb hsum using fun j => hspan (target j - p j)
  have hT (k : ι × A) := exists_period_ray_adjustment μ D k.1 (ρ k) (d k.1) (ray k.2)
    (hρ k) (hd k.1) (hx k) (hρx k) (hdx k) (hAlign k) (hsep k) (b k.1 k.2) (hb k.1 k.2)
  choose t _ ht using hT
  let r (k : ι × A) : C(K, ℝ) := ContinuousMap.const K (t k) * ρ k
  have hr (k x) : r k x = t k * ρ k x := rfl
  let R : C(K, ℝ) := ∑ k, r k
  have hR (x) : R x = ∑ k, r k x := by simp [R]
  refine ⟨R, fun j => ?_⟩
  have hrdisj (x : K) : Pairwise (fun k l => r k x = 0 ∨ r l x = 0) := by
    intro k l hkl
    exact (hdisj x hkl).imp
      (fun hk => by simp only [hr,hk,mul_zero]) (fun hl => by simp only [hr,hl,mul_zero])
  have hsplit := integral_exp_sum_sub_one_of_pairwise_support (μ j) (D j) r hrdisj
  have he (x : K) : (Real.exp (R x) : ℂ) * D j x =
      ((Real.exp (∑ k, r k x) - 1 : ℝ) : ℂ) * D j x + D j x := by
    rw [hR, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hkcont : Continuous (fun x => ((Real.exp (∑ k, r k x) - 1 : ℝ) : ℂ) * D j x) := by
    simp_rw [← hR]
    exact (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp R.continuous).sub
      continuous_const)).mul (D j).continuous
  simp_rw [he]
  rw [integral_add (hkcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((D j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hsplit]
  simp_rw [hr, ht]
  change (∑ k : ι × A, if j = k.1 then (b k.1 k.2 : ℂ) * ray k.2 else 0) + p j = target j
  rw [Fintype.sum_prod_type]
  have hs : (∑ i, ∑ a, if j = i then (b i a : ℂ) * ray a else 0) =
      ∑ a, (b j a : ℂ) * ray a := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [hs, hsum, sub_add_cancel]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_prescribed_periods_of_rayPatches
