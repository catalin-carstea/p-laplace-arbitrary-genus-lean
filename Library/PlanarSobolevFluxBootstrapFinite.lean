import PlanarWeakFluxSplit
import PlanarSobolevNormalBootstrap
import FiniteSobolevMultiplication

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000

open Filter Set TopologicalSpace MeasureTheory Matrix InnerProductSpace LineDeriv
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Higher boundary regularity in the normal direction follows from the weak
principal equation once one additional tangential derivative is available.
This is the Sobolev step on the closed side of a flat chart. -/
theorem planar_exists_sobolev_order_of_weak_flux_and_tangent_nat
    {Ω : Opens E} {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E)))
    (hΩU : closure (Ω : Set E) ⊆ U)
    (m : ℕ) {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ (m + 1 : ℕ) (fun x => a x i j) U)
    (j k : Fin 2) (hjk : j ≠ k) (hAk : ∀ x ∈ U, a x k k ≠ 0)
    (u : W1p volume Ω 2)
    (W : Wkp volume Ω 2 (m + 1)) (hW : Wkp.value (m + 1) W = W1p.value u)
    (T : Wkp volume Ω 2 (m + 1))
    (hT : HasWeakLineDerivOn volume Ω (W1p.value u) (Wkp.value (m + 1) T) (b j))
    (F : Wkp volume Ω 2 m)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value m F x) :
    ∃ V : Wkp volume Ω 2 (m + 2), Wkp.value (m + 2) V = W1p.value u := by
  let μ := (volume : Measure E).restrict (Ω : Set E)
  let grad (i : Fin 2) (x : E) := innerSL ℝ (W1p.gradient u x) (b i)
  have hDer (i : Fin 2) : HasWeakLineDerivOn volume Ω (W1p.value u) (grad i) (b i) :=
    (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b i)
  have hsub : (Ω : Set E) ⊆ U := subset_closure.trans hΩU
  have hlow (i j : Fin 2) : ContDiffOn ℝ m (fun x => a x i j) U :=
    (ha i j).of_le (by exact_mod_cast Nat.le_succ m)
  have hm : (m + 1 : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hcd (i j : Fin 2) (v : E) :
      ContDiffOn ℝ m (fun x => fderiv ℝ (fun z => a z i j) x v) U :=
    ((ha i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  choose base hbase using fun i => Wkp.exists_hasWeakLineDerivOn_value m W (b i)
  have hbaseAe (i : Fin 2) : (Wkp.value m (base i) : E → ℝ) =ᵐ[μ] grad i := by
    have h := hbase i
    rw [hW] at h
    exact h.ae_eq (hDer i)
  have hTAe : (Wkp.value (m + 1) T : E → ℝ) =ᵐ[μ] grad j :=
    hT.ae_eq (hDer j)
  choose DT hDT using fun i => Wkp.exists_hasWeakLineDerivOn_value m T (b i)
  have hdt (i : Fin 2) : HasWeakLineDerivOn volume Ω (grad j) (Wkp.value m (DT i)) (b i) :=
    (hDT i).congr_ae hTAe
  have hcomm (i : Fin 2) : HasWeakLineDerivOn volume Ω (grad i) (Wkp.value m (DT i)) (b j) := by
    have h : HasWeakLineDerivOn volume Ω (fun x => ⟪W1p.gradient u x, b j⟫_ℝ)
        (Wkp.value m (DT i)) (b i) := by simpa only [grad, innerSL_apply_apply] using hdt i
    simpa only [grad, innerSL_apply_apply] using W1p.hasWeakLineDerivOn_inner_gradient_comm h
  let second (p : Fin 2 × Fin 2) := if p.2 = j then DT p.1 else DT p.2
  have hsecond (p : Fin 2 × Fin 2) (hp : p ≠ (k, k)) :
      HasWeakLineDerivOn volume Ω (grad p.2) (Wkp.value m (second p)) (b p.1) := by
    rcases p with ⟨i, q⟩
    by_cases hq : q = j
    · subst q
      simpa only [second, ite_eq_left rfl] using hdt i
    · have hi : i = j := by
        fin_cases q <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | simp
      subst i
      simpa only [second, ite_eq_right hq] using hcomm q
  choose M₁ hM₁ using fun (p : Fin 2 × Fin 2) => exists_wkp_value_mul_of_contDiffOn_nat hU hΩ hΩU m
    (hlow p.1 p.2) (second p)
  choose M₂ hM₂ using fun (p : Fin 2 × Fin 2) => exists_wkp_value_mul_of_contDiffOn_nat hU hΩ hΩU m
    (hcd p.1 p.2 (b p.1)) (base p.2)
  let M (p : Fin 2 × Fin 2) := M₁ p + M₂ p
  have hM (p : Fin 2 × Fin 2) (hp : p ≠ (k, k)) :
      HasWeakLineDerivOn volume Ω (fun x => a x p.1 p.2 • grad p.2 x)
        (Wkp.value m (M p)) (b p.1) := by
    refine ((hsecond p hp).contDiffOn_smul_of_ne_zero ((ha p.1 p.2).mono hsub) hm).congr_ae_deriv ?_
    filter_upwards [hM₁ p, hM₂ p, hbaseAe p.2, Lp.coeFn_add (Wkp.value m (M₁ p))
      (Wkp.value m (M₂ p))] with x h1 h2 h3 h4
    change _ = Wkp.value m (M₁ p + M₂ p) x
    rw [Wkp.value_add, h4, Pi.add_apply, h1, h2, h3]
    simp only [smul_eq_mul]
  let S := (Finset.univ : Finset (Fin 2 × Fin 2)).erase (k, k)
  let Y : Wkp volume Ω 2 m := -(F + ∑ p ∈ S, M p)
  have hY : (Wkp.value m Y : E → ℝ) =ᵐ[μ] fun x => -(Wkp.value m F x + ∑ p ∈ S, Wkp.value m (M p) x) := by
    have hn := Lp.coeFn_neg (Wkp.value m (F + ∑ p ∈ S, M p))
    have hadd := Lp.coeFn_add (Wkp.value m F) (Wkp.value m (∑ p ∈ S, M p))
    have hs := Lp.coeFn_fun_finsetSum S (Wkp.value m ∘ M)
    filter_upwards [hn, hadd, hs] with x hxN hxA hxS
    change Wkp.value m (-(F + ∑ p ∈ S, M p)) x = _
    rw [show Wkp.value m (-(F + ∑ p ∈ S, M p)) = -Wkp.value m (F + ∑ p ∈ S, M p) from
      map_neg (Wkp.valueL m) _, hxN, Pi.neg_apply, Wkp.value_add, hxA, Pi.add_apply]
    have hsum : Wkp.value m (∑ p ∈ S, M p) = ∑ p ∈ S, Wkp.value m (M p) := map_sum (Wkp.valueL m) _ _
    rw [hsum]
    exact congrArg (fun y => -(Wkp.value m F x + y)) hxS
  have hFlux := planar_hasWeakNormalFluxDerivative k (fun i j => (ha i j).continuousOn.mono hsub)
    u (Wkp.value m F) (Lp.locallyIntegrableOn _ (by norm_num)) hu (fun p => Wkp.value m (M p)) hM
  have hFlux' : HasWeakLineDerivOn volume Ω (fun x => a x k k • grad k x)
      (Wkp.value m Y) (b k) := hFlux.congr_ae_deriv hY.symm
  let invA (x : E) := (a x k k)⁻¹
  have hinvA : ContDiffOn ℝ (m + 1 : ℕ) invA U := (ha k k).inv hAk
  have hdi : ContDiffOn ℝ m (fun x => fderiv ℝ invA x (b k) * a x k k) U :=
    (((hinvA.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)).mul (hlow k k)
  obtain ⟨Z₁, hZ₁⟩ := exists_wkp_value_mul_of_contDiffOn_nat hU hΩ hΩU m (hinvA.of_le (by exact_mod_cast Nat.le_succ m)) Y
  obtain ⟨Z₂, hZ₂⟩ := exists_wkp_value_mul_of_contDiffOn_nat hU hΩ hΩU m hdi (base k)
  have hN : HasWeakLineDerivOn volume Ω (grad k) (Wkp.value m (Z₁ + Z₂)) (b k) := by
    refine ((hFlux'.contDiffOn_smul_of_ne_zero (hinvA.mono hsub) hm).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      simp only [smul_eq_mul, invA, ← mul_assoc, inv_mul_cancel₀ (hAk x (hsub hx)), one_mul]
    · filter_upwards [hZ₁, hZ₂, hbaseAe k, Lp.coeFn_add (Wkp.value m Z₁) (Wkp.value m Z₂)] with
        x h1 h2 h3 h4
      rw [Wkp.value_add, h4, Pi.add_apply, h1, h2, h3]
      simp only [smul_eq_mul, mul_assoc]
  exact planar_exists_sobolev_order_of_tangent_and_normal_second u m j k hjk T _ hT hN

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_exists_sobolev_order_of_weak_flux_and_tangent_nat
