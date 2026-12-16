import WolffDifferentiatedEnergy
import TauCeti.Analysis.Sobolev.Wkp.Restriction

noncomputable section

open MeasureTheory TauCeti TauCeti.PDE Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- One interior regularity step lifts the differentiated equations on
the same smaller domain and assembles their compatible weak derivatives. -/
theorem exists_Wkp_next_of_interior_step
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E} (hV : V ≤ Ω)
    {a : E → Matrix ι ι ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    (k : ℕ) (hk : k ≤ 1) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hJets : ∀ (l i j : ι), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
      let q (x : E) := fderiv ℝ p x (e i)
      ∀ x ∈ Ω, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |q x| ≤ M ∧ ‖∇ q x‖ ≤ M)
    (hLift : ∀ (d : Wkp μ Ω 2 (k + 1)) (G : Wkp μ Ω 2 k),
      (∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder k d) v.val =
        ∫ x in Ω, Wkp.value k G x * W1p.value v.val x ∂μ) →
      ∃ D : Wkp μ V 2 (k + 2), Wkp.lowerOrder (k + 1) D = Wkp.restrictL hV (k + 1) d ∧
        ‖D‖ ≤ C * (‖d‖ + ‖G‖))
    (F : Wkp μ Ω 2 (k + 1)) (w : Wkp μ Ω 2 (k + 2))
    (hw : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder (k + 1) w) v.val =
      ∫ x in Ω, Wkp.value (k + 1) F x * W1p.value v.val x ∂μ) :
    ∃ W : Wkp μ V 2 (k + 3), Wkp.lowerOrder (k + 2) W = Wkp.restrictL hV (k + 2) w ∧
      ‖W‖ ≤ ‖w‖ + (Fintype.card ι : ℝ) *
        (C * (‖w‖ + ‖F‖ + 4 * (Fintype.card ι : ℝ) ^ 2 * M * ‖w‖)) := by
  choose d hd hdN using fun l => exists_sobolev_lineDeriv_norm (k + 1) w (e l)
  have hD (l : ι) : ‖d l‖ ≤ ‖w‖ := by
    simpa only [(e).norm_eq_one, one_mul] using hdN l
  let u := Wkp.firstOrder (k + 1) w
  have hv : Wkp.value (k + 2) w = W1p.value u := (Wkp.value_firstOrder (k + 1) w).symm
  choose g G hg hgN hGN hgEq using fun l =>
    exists_differentiated_energy_norm ha hcoeff k hk (e l) hM (hJets l) F w u hv hw
  have hgD (l : ι) : g l = Wkp.firstOrder k (d l) := by
    apply W1p.ext_value
    rw [Wkp.value_firstOrder]
    exact Lp.ext ((hg l).ae_eq ((hd l).congr_ae (by rw [hv])))
  have hEq (l : ι) (v : W1p0 μ Ω 2) : energyFormH1 a 0 0 (Wkp.firstOrder k (d l)) v.val =
      ∫ x in Ω, Wkp.value k (G l) x * W1p.value v.val x ∂μ := by
    rw [← hgD l]
    exact hgEq l v
  choose D hLow hDN using fun l => hLift (d l) (G l) (hEq l)
  let uV := Wkp.restrictL hV (k + 2) w
  have hDtest (l : ι) : HasWeakLineDerivOn μ V (Wkp.value (k + 2) uV)
      (Wkp.value (k + 2) (D l)) (e l) := by
    refine (((hd l).mono hV).congr_ae (Wkp.value_restrictL_ae hV (k + 2) w).symm).congr_ae_deriv ?_
    change (Wkp.value (k + 1) (d l) : E → ℝ) =ᵐ[μ.restrict V] Wkp.value (k + 2) (D l)
    rw [Wkp.value_succ (k + 1) (D l), hLow l]
    exact (Wkp.value_restrictL_ae hV (k + 1) (d l)).symm
  obtain ⟨W, hW, hWN⟩ := exists_Wkp_succ_from_basis_derivs e (k + 1) uV D hDtest
  refine ⟨W, hW, hWN.trans ?_⟩
  have hBound (i : ι) : ‖D i‖ ≤ C *
      (‖w‖ + ‖F‖ + 4 * (Fintype.card ι : ℝ) ^ 2 * M * ‖w‖) := by
    have hFG := hGN i
    rw [(e).norm_eq_one, one_mul] at hFG
    exact (hDN i).trans (mul_le_mul_of_nonneg_left (by linarith [hD i]) hC)
  calc
    _ ≤ ‖w‖ + ∑ i : ι, C * (‖w‖ + ‖F‖ + 4 * (Fintype.card ι : ℝ) ^ 2 * M * ‖w‖) :=
      add_le_add (Wkp.norm_restrictL_le hV (k + 2) w) (Finset.sum_le_sum fun i _ => hBound i)
    _ = _ := by simp

#print axioms exists_Wkp_next_of_interior_step

end PLaplaceGenus.Wolff
