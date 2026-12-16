import PlanarFiniteDifferentiatedEnergy
import PlanarFiniteDifferentiatedFlux
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.HigherOrder

noncomputable section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 175000

open Filter Set TopologicalSpace MeasureTheory Matrix InnerProductSpace LineDeriv
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem planar_energyFormH1_eq_neg_integral_flux
    {Ω : Opens E} {A : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) Ω)
    (u : W1p volume Ω 2) (G : Fin 2 → Fin 2 → E → ℝ)
    (hG : ∀ i j, HasWeakLineDerivOn volume Ω
      (fun x => A x i j • innerSL ℝ (W1p.gradient u x) (b j)) (G i j) (b i))
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      -(∫ x, (φ : E → ℝ) x • ∑ i, ∑ j, G i j x) := by
  rw [planar_energyFormH1_flux_test hA,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (hG i j).integral_lineDeriv_smul_eq_neg_integral_smul φ]
  simp only [Finset.sum_neg_distrib, neg_inj]
  have hi (i j : Fin 2) : Integrable (fun x => φ x • G i j x) volume :=
    φ.integrable_smul (hG i j).locallyIntegrableOn_deriv
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

/-- A weak directional derivative satisfies the differentiated equation with
Wᵐ,² forcing when the principal coefficient has only C^{m+2} regularity.
The parent solution must already have the corresponding m+2 Sobolev orders. -/
theorem planar_finite_differentiated_equation
    {Ω : Opens E} {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E)))
    (hΩU : closure (Ω : Set E) ⊆ U)
    (m : ℕ) {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ (m + 2 : ℕ) (fun x => a x i j) U)
    {u d : W1p volume Ω 2} {e : E}
    (W : Wkp volume Ω 2 (m + 2)) (hW : Wkp.value (m + 2) W = W1p.value u)
    (F : Wkp volume Ω 2 (m + 1))
    (hd : HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.value d) e)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value (m + 1) F x) :
    ∃ G : Wkp volume Ω 2 m, ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x, (φ : E → ℝ) x • Wkp.value m G x := by
  let μ : Measure E := volume.restrict Ω
  have hsub : (Ω : Set E) ⊆ U := subset_closure.trans hΩU
  have h1 : (1 : ℕ∞ω) ≤ ((m + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ m + 2)
  let A (x : E) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    fderiv ℝ (fun y => a y i j) x e
  have hA (i j : Fin 2) : ContDiffOn ℝ (m + 1 : ℕ) (fun x => A x i j) U := by
    exact ((ha i j).fderiv_of_isOpen hU (by norm_num [Nat.cast_add, add_assoc])).clm_apply contDiffOn_const
  obtain ⟨G, hG⟩ := planar_exists_differentiated_flux_derivatives hU hΩ hΩU m hA W hW
  obtain ⟨Fd, hFd⟩ := Wkp.exists_hasWeakLineDerivOn_value m F e
  have hAC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω := fun i j => ((ha i j).of_le h1).mono hsub
  refine ⟨Fd + ∑ i, ∑ j, G i j, fun φ => ?_⟩
  have hDφ : energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      -(∫ x, (∂_{e} φ) x • Wkp.value (m + 1) F x) -
        energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
    rw [← hu (∂_{e} φ)]
    exact planar_energyFormH1_transfer_derivative hAC hd φ
  have hφ : (∫ x, (∂_{e} φ) x • Wkp.value (m + 1) F x) =
      -(∫ x, φ x • Wkp.value m Fd x) := by
    simpa only [TestFunction.lineDerivOp_apply] using hFd.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hB := planar_energyFormH1_eq_neg_integral_flux (fun i j => (hA i j).continuousOn.mono hsub)
    u (fun i j => Wkp.value m (G i j)) hG φ
  rw [hDφ, hφ, neg_neg, hB, sub_neg_eq_add]
  have hloc (i : Fin 2) : LocallyIntegrableOn (fun x => ∑ j, Wkp.value m (G i j) x) Ω volume := by
    simpa only [Finset.sum_apply] using (locallyIntegrableOn_finsetSum Finset.univ
      fun j _ => (hG i j).locallyIntegrableOn_deriv)
  have hlocsum : LocallyIntegrableOn (fun x => ∑ i, ∑ j, Wkp.value m (G i j) x) Ω volume := by
    simpa only [Finset.sum_apply] using (locallyIntegrableOn_finsetSum Finset.univ fun i _ => hloc i)
  rw [← integral_add (φ.integrable_smul hFd.locallyIntegrableOn_deriv) (φ.integrable_smul hlocsum)]
  have he : ∀ᵐ x ∂μ, Wkp.value m (Fd + ∑ i, ∑ j, G i j) x =
      Wkp.value m Fd x + ∑ i, ∑ j, Wkp.value m (G i j) x := by
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add (Wkp.value m Fd) _,
      Wkp.value_finsetSum_ae m Finset.univ (fun i => ∑ j, G i j),
      (Filter.eventually_all_finset Finset.univ).2 fun i _ =>
        Wkp.value_finsetSum_ae m Finset.univ (fun j => G i j)] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂]
    exact congrArg _ (Finset.sum_congr rfl h₃)
  simp only [← smul_add]
  conv_lhs => rw [← setIntegral_smul_eq_integral_smul φ]
  conv_rhs => rw [← setIntegral_smul_eq_integral_smul φ]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (fun y : ℝ => φ x • y) hx.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_finite_differentiated_equation
