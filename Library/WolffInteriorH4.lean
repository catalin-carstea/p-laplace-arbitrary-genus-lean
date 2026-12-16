import WolffInteriorHigherStep
import WolffInteriorH2
import TauCeti.Analysis.PDE.EnergyForm.Restriction

noncomputable section

open MeasureTheory TauCeti TauCeti.PDE Set TopologicalSpace
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

theorem firstOrder_restrict_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω V : Opens E} (hV : V ≤ Ω) (k : ℕ) (w : Wkp μ Ω 2 (k + 1)) :
    Wkp.firstOrder k (Wkp.restrictL hV (k + 1) w) = W1p.restrictL hV (Wkp.firstOrder k w) := by
  apply W1p.ext_value
  apply Lp.ext
  rw [Wkp.value_firstOrder]
  exact (Wkp.value_restrictL_ae hV (k + 1) w).trans (by
    have h := W1p.value_restrictL_ae hV (Wkp.firstOrder k w)
    rw [Wkp.value_firstOrder] at h
    exact Filter.EventuallyEq.symm h)

private theorem restrict_principal_energy {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω V : Opens E} (hV : V ≤ Ω) {a : E → Matrix ι ι ℝ}
    (hA : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    (k l : ℕ) (w : Wkp μ Ω 2 (k + 1)) (F : Wkp μ Ω 2 l)
    (hw : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder k w) v.val =
      ∫ x in Ω, Wkp.value l F x * W1p.value v.val x ∂μ)
    (v : W1p0 μ V 2) :
    energyFormH1 a 0 0 (Wkp.firstOrder k (Wkp.restrictL hV (k + 1) w)) v.val =
      ∫ x in V, Wkp.value l (Wkp.restrictL hV l F) x * W1p.value v.val x ∂μ := by
  have hle := Measure.restrict_mono_set μ (SetLike.coe_subset_coe.2 hV)
  have hTest := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hA _ _).1 hw
  rw [firstOrder_restrict_eq]
  refine (forall_energyFormH1_restrictL_eq_setIntegral hV (hA.mono_measure hle)
    hTest ((Lp.memLp (Wkp.value l F)).mono_measure hle) v).trans (integral_congr_ae ?_)
  exact (Wkp.value_restrictL_ae hV l F).symm.mono fun x hx => congrArg (· * W1p.value v.val x) hx

theorem strengthen_data_norm {C S T M : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    S + n * (C * (S + T + 4 * (n : ℝ) ^ 2 * M * S)) ≤
      (1 + n * C * (1 + 4 * (n : ℝ) ^ 2 * M)) * (S + T) := by
  have hK : 0 ≤ (n : ℝ) * C * (4 * (n : ℝ) ^ 2 * M) := by positivity
  nlinarith [mul_nonneg hK hT]

/-- The first differentiated step, from H² to H³, on a smaller region.
The supplied second-order estimate is instantiated by the cutoff theorem. -/
theorem exists_W3p_norm_of_W2p
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E} (hV : V ≤ Ω)
    {a : E → Matrix ι ι ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hJets : ∀ (l i j : ι), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
      let q (x : E) := fderiv ℝ p x (e i)
      ∀ x ∈ Ω, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |q x| ≤ M ∧ ‖∇ q x‖ ≤ M)
    (h₂ : ∀ (d : Wkp μ Ω 2 1) (G : Wkp μ Ω 2 0),
      (∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 0 d) v.val =
        ∫ x in Ω, Wkp.value 0 G x * W1p.value v.val x ∂μ) →
      ∃ D : Wkp μ V 2 2, Wkp.lowerOrder 1 D = Wkp.restrictL hV 1 d ∧ ‖D‖ ≤ C * (‖d‖ + ‖G‖))
    (F : Wkp μ Ω 2 1) (w : Wkp μ Ω 2 2)
    (hw : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 1 w) v.val =
      ∫ x in Ω, Wkp.value 1 F x * W1p.value v.val x ∂μ) :
    ∃ W : Wkp μ V 2 3, Wkp.lowerOrder 2 W = Wkp.restrictL hV 2 w ∧
      ‖W‖ ≤ (1 + (Fintype.card ι : ℝ) * C * (1 + 4 * (Fintype.card ι : ℝ) ^ 2 * M)) *
        (‖w‖ + ‖F‖) := by
  obtain ⟨W, hW, hn⟩ := exists_Wkp_next_of_interior_step hV ha hcoeff 0 (by norm_num)
    hM hC hJets h₂ F w hw
  exact ⟨W, hW, hn.trans (strengthen_data_norm hC (norm_nonneg _) hM)⟩

/-- The two differentiated interior steps for an H² scalar principal
datum. Both lower-order readouts remain the original restricted solution. -/
theorem exists_W4p_norm_of_W2p
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V X : Opens E} (hV : V ≤ Ω) (hX : X ≤ V)
    {a : E → Matrix ι ι ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    {M C₁ C₂ : ℝ} (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hJets : ∀ (l i j : ι), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
      let q (x : E) := fderiv ℝ p x (e i)
      ∀ x ∈ Ω, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |q x| ≤ M ∧ ‖∇ q x‖ ≤ M)
    (h₂₁ : ∀ (d : Wkp μ Ω 2 1) (G : Wkp μ Ω 2 0),
      (∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 0 d) v.val =
        ∫ x in Ω, Wkp.value 0 G x * W1p.value v.val x ∂μ) →
      ∃ D : Wkp μ V 2 2, Wkp.lowerOrder 1 D = Wkp.restrictL hV 1 d ∧ ‖D‖ ≤ C₁ * (‖d‖ + ‖G‖))
    (h₂₂ : ∀ (d : Wkp μ V 2 1) (G : Wkp μ V 2 0),
      (∀ v : W1p0 μ V 2, energyFormH1 a 0 0 (Wkp.firstOrder 0 d) v.val =
        ∫ x in V, Wkp.value 0 G x * W1p.value v.val x ∂μ) →
      ∃ D : Wkp μ X 2 2, Wkp.lowerOrder 1 D = Wkp.restrictL hX 1 d ∧ ‖D‖ ≤ C₂ * (‖d‖ + ‖G‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F w : Wkp μ Ω 2 2),
      (∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 1 w) v.val =
        ∫ x in Ω, Wkp.value 2 F x * W1p.value v.val x ∂μ) →
      ∃ W : Wkp μ X 2 4, Wkp.lowerOrder 2 (Wkp.lowerOrder 3 W) = Wkp.restrictL (hX.trans hV) 2 w ∧
        ‖W‖ ≤ C * (‖w‖ + ‖F‖) := by
  let B := 1 + 4 * (Fintype.card ι : ℝ) ^ 2 * M
  let K₁ := 1 + (Fintype.card ι : ℝ) * C₁ * B
  let K₂ := 1 + (Fintype.card ι : ℝ) * C₂ * B
  let K₃ := 1 + (Fintype.card ι : ℝ) * K₂ * B
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁, B]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂, B]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp only [K₃, B]; positivity
  refine ⟨K₃ * (K₁ + 1), by positivity, ?_⟩
  intro F w hw
  have hF₁ : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 1 w) v.val =
      ∫ x in Ω, Wkp.value 1 (Wkp.lowerOrder 1 F) x * W1p.value v.val x ∂μ := by
    rw [← Wkp.value_succ]
    exact hw
  obtain ⟨w₃, hw₃, hw₃N⟩ := exists_W3p_norm_of_W2p hV ha hcoeff hM hC₁ hJets h₂₁
    (Wkp.lowerOrder 1 F) w hF₁
  let Fv := Wkp.restrictL hV 2 F
  have hEq : ∀ v : W1p0 μ V 2, energyFormH1 a 0 0 (Wkp.firstOrder 2 w₃) v.val =
      ∫ x in V, Wkp.value 2 Fv x * W1p.value v.val x ∂μ := by
    rw [Wkp.firstOrder_succ, hw₃]
    exact restrict_principal_energy hV hcoeff 1 2 w F hw
  have hle := Measure.restrict_mono_set μ (SetLike.coe_subset_coe.2 hV)
  have hcoeffV := hcoeff.mono_measure hle
  have hJetsV (l i j : ι) (x : E) (hx : x ∈ V) := hJets l i j x (hV hx)
  have h₃ : ∀ (d : Wkp μ V 2 2) (G : Wkp μ V 2 1),
      (∀ v : W1p0 μ V 2, energyFormH1 a 0 0 (Wkp.firstOrder 1 d) v.val =
        ∫ x in V, Wkp.value 1 G x * W1p.value v.val x ∂μ) →
      ∃ D : Wkp μ X 2 3, Wkp.lowerOrder 2 D = Wkp.restrictL hX 2 d ∧ ‖D‖ ≤ K₂ * (‖d‖ + ‖G‖) :=
    fun d G hd => exists_W3p_norm_of_W2p hX ha hcoeffV hM hC₂ hJetsV h₂₂ G d hd
  obtain ⟨W, hW, hWN⟩ := exists_Wkp_next_of_interior_step hX ha hcoeffV 1 (by norm_num)
    hM hK₂ hJetsV h₃ Fv w₃ hEq
  refine ⟨W, ?_, ?_⟩
  · rw [hW, Wkp.lowerOrder_restrictL, hw₃, Wkp.restrictL_restrictL]
  · refine hWN.trans ((strengthen_data_norm hK₂ (norm_nonneg _) hM).trans ?_)
    have hWb : ‖w₃‖ ≤ K₁ * (‖w‖ + ‖F‖) := hw₃N.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (Wkp.norm_lowerOrder_le 1 F) _) hK₁)
    have hFb : ‖Fv‖ ≤ ‖F‖ := Wkp.norm_restrictL_le hV 2 F
    change K₃ * (‖w₃‖ + ‖Fv‖) ≤ _
    calc
      _ ≤ K₃ * (K₁ * (‖w‖ + ‖F‖) + ‖F‖) := by gcongr
      _ ≤ K₃ * (K₁ * (‖w‖ + ‖F‖) + (‖w‖ + ‖F‖)) := by
        gcongr
        exact le_add_of_nonneg_left (norm_nonneg _)
      _ = _ := by ring

#print axioms exists_W3p_norm_of_W2p
#print axioms exists_W4p_norm_of_W2p

end PLaplaceGenus.Wolff
