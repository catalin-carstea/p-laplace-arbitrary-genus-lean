import WolffInteriorH4
import WolffPrincipalForcing

noncomputable section

set_option maxHeartbeats 2200000

open MeasureTheory TauCeti TauCeti.PDE Set TopologicalSpace Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- Scalar sources for the principal part of a weak equation with drift
and mass. The sign of the data is the sign for the energy pairing. -/
def HasWeakDriftEquation {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (a : E → Matrix ι ι ℝ) (b : E → E) (c : E → ℝ)
    (u : W1p μ Ω 2) (F : Lp ℝ 2 (μ.restrict Ω)) : Prop :=
  ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 u v.val =
    ∫ x in Ω, (F x + ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) * W1p.value v.val x ∂μ

private theorem scalar_datum_eq_energy {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {a : E → Matrix ι ι ℝ} {b : E → E} {c : E → ℝ}
    {u : W1p μ Ω 2} {F f : Lp ℝ 2 (μ.restrict Ω)}
    (hu : HasWeakDriftEquation a b c u F)
    (hf : f =ᵐ[μ.restrict Ω] (fun x => F x + ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x))
    (v : W1p0 μ Ω 2) :
    energyFormH1 a 0 0 u v.val = ∫ x in Ω, f x * W1p.value v.val x ∂μ :=
  (hu v).trans (integral_congr_ae (hf.symm.mono fun x hx => congrArg (· * W1p.value v.val x) hx))

private theorem HasWeakDriftEquation.restrict {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω V : Opens E} (hV : V ≤ Ω) {a : E → Matrix ι ι ℝ} {b : E → E} {c : E → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    {u : W1p μ Ω 2} {F f : Lp ℝ 2 (μ.restrict Ω)} {F' : Lp ℝ 2 (μ.restrict V)}
    (hu : HasWeakDriftEquation a b c u F)
    (hf : f =ᵐ[μ.restrict Ω] (fun x => F x + ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x))
    (hFp : F' =ᵐ[μ.restrict V] F) :
    HasWeakDriftEquation a b c (W1p.restrictL hV u) F' := by
  have hle := Measure.restrict_mono_set μ (SetLike.coe_subset_coe.2 hV)
  have hTest := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u).1
    (scalar_datum_eq_energy hu hf)
  intro v
  refine (forall_energyFormH1_restrictL_eq_setIntegral hV (hcoeff.mono_measure hle)
    hTest ((Lp.memLp f).mono_measure hle) v).trans (integral_congr_ae ?_)
  filter_upwards [hf.filter_mono (ae_mono hle), hFp,
    W1p.value_restrictL_ae hV u, W1p.gradient_restrictL_ae hV u] with x hx hxF hxV hxG
  change f x * W1p.value v.val x = _
  rw [hx, hxF, hxV, hxG]

/-- A quantitative second-order principal estimate between two open
sets. The cutoff construction supplies this property. -/
def W2pInteriorEstimate {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω V : Opens E} (hV : V ≤ Ω) (a : E → Matrix ι ι ℝ) (C : ℝ) : Prop :=
  ∀ (d : Wkp μ Ω 2 1) (G : Wkp μ Ω 2 0),
    (∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 0 d) v.val =
      ∫ x in Ω, Wkp.value 0 G x * W1p.value v.val x ∂μ) →
    ∃ D : Wkp μ V 2 2, Wkp.lowerOrder 1 D = Wkp.restrictL hV 1 d ∧ ‖D‖ ≤ C * (‖d‖ + ‖G‖)

/-- Bound depending only on dimension and the common derivative and
second-order estimate bounds. -/
def weakDriftH4Constant (n : ℕ) (M C₁ C₂ C₃ : ℝ) : ℝ :=
  let A := ((n : ℝ) + 1) * (2 + 4 * (n : ℝ)) * M
  let J := 1 + 4 * (n : ℝ) ^ 2 * M
  let B₁ := C₁ * (1 + A)
  let B₂ := (1 + (n : ℝ) * C₂ * J) * ((1 + A) * B₁ + 1)
  (1 + (n : ℝ) * (1 + (n : ℝ) * C₃ * J) * J) * ((1 + A) * B₂ + 1)

theorem weakDriftH4Constant_nonneg (n : ℕ) {M C₁ C₂ C₃ : ℝ}
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    0 ≤ weakDriftH4Constant n M C₁ C₂ C₃ := by
  dsimp [weakDriftH4Constant]
  positivity

/-- Three nested interior steps give quantitative H⁴ regularity for a
weak equation with drift and mass and with H² forcing. The principal
forcing is rebuilt with the actual weak derivative after each step. -/
theorem exists_W4p_norm_of_weakDrift_uniform
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V X Y : Opens E}
    (hV : V ≤ Ω) (hX : X ≤ V) (hY : Y ≤ X)
    {a : E → Matrix ι ι ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    {b : E → E} (hb : ContDiff ℝ ∞ b) {c : E → ℝ} (hc : ContDiff ℝ ∞ c)
    {M C₁ C₂ C₃ : ℝ} (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hJets : ∀ (l i j : ι), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
      let q (x : E) := fderiv ℝ p x (e i)
      ∀ x ∈ Ω, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |q x| ≤ M ∧ ‖∇ q x‖ ≤ M)
    (hB : ∀ j x, x ∈ Ω → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
      ∀ i : ι, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M)
    (hC : ∀ x ∈ Ω, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
      ∀ i : ι, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M)
    (h₂₁ : W2pInteriorEstimate (μ := μ) hV a C₁)
    (h₂₂ : W2pInteriorEstimate (μ := μ) hX a C₂)
    (h₂₃ : W2pInteriorEstimate (μ := μ) hY a C₃) :
    ∀ (F : Wkp μ Ω 2 2) (u : Wkp μ Ω 2 1),
      HasWeakDriftEquation a b c u (Wkp.value 2 F) →
      ∃ W : Wkp μ Y 2 4, Wkp.value 4 W =ᵐ[μ.restrict Y] Wkp.value 1 u ∧
        ‖W‖ ≤ weakDriftH4Constant (Fintype.card ι) M C₁ C₂ C₃ * (‖u‖ + ‖F‖) := by
  let A := ((Fintype.card ι : ℝ) + 1) * (2 + 4 * (Fintype.card ι : ℝ)) * M
  let J := 1 + 4 * (Fintype.card ι : ℝ) ^ 2 * M
  let B₁ := C₁ * (1 + A)
  let B₂ := (1 + (Fintype.card ι : ℝ) * C₂ * J) * ((1 + A) * B₁ + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  intro F u hu
  let S := ‖u‖ + ‖F‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hFU : ‖F‖ ≤ S := by dsimp [S]; exact le_add_of_nonneg_left (norm_nonneg _)
  let F₀ := Wkp.lowerOrder 0 (Wkp.lowerOrder 1 F)
  have hF₀ : Wkp.value 0 F₀ = Wkp.value 2 F := by simp only [F₀, ← Wkp.value_succ]
  have hF₀N : ‖F₀‖ ≤ ‖F‖ := (Wkp.norm_lowerOrder_le 0 _).trans (Wkp.norm_lowerOrder_le 1 F)
  obtain ⟨G₀, hG₀, hG₀N⟩ := exists_principal_datum_norm hb hc hM hB hC 0 (by norm_num) F₀ u
  rw [hF₀, Wkp.firstOrder_zero] at hG₀
  obtain ⟨u₂, hu₂, hu₂N⟩ := h₂₁ u G₀ (by
    rw [Wkp.firstOrder_zero]
    exact scalar_datum_eq_energy hu hG₀)
  have hU₂N : ‖u₂‖ ≤ B₁ * S := by
    refine hu₂N.trans ?_
    dsimp only [B₁]
    rw [mul_assoc]
    have hG₀N' : ‖G₀‖ ≤ ‖F‖ + A * ‖u‖ := hG₀N.trans (add_le_add hF₀N le_rfl)
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    dsimp only [S]
    nlinarith [mul_nonneg hA (norm_nonneg F)]
  let Fv := Wkp.restrictL hV 2 F
  have hFvN : ‖Fv‖ ≤ S := (Wkp.norm_restrictL_le hV 2 F).trans hFU
  have hCoeffV := hcoeff.mono_measure (Measure.restrict_mono_set μ (SetLike.coe_subset_coe.2 hV))
  have hu₂Eq : HasWeakDriftEquation a b c (Wkp.firstOrder 1 u₂) (Wkp.value 2 Fv) := by
    rw [Wkp.firstOrder_one, hu₂, Wkp.restrictL_one]
    exact HasWeakDriftEquation.restrict hV hcoeff hu hG₀ (Wkp.value_restrictL_ae hV 2 F)
  obtain ⟨G₁, hG₁, hG₁N⟩ := exists_principal_datum_norm hb hc hM
    (fun j x hx => hB j x (hV hx)) (fun x hx => hC x (hV hx))
    1 (by norm_num) (Wkp.lowerOrder 1 Fv) u₂
  rw [← Wkp.value_succ] at hG₁
  have hG₁N' : ‖G₁‖ ≤ S + A * ‖u₂‖ :=
    hG₁N.trans (add_le_add ((Wkp.norm_lowerOrder_le 1 Fv).trans hFvN) le_rfl)
  have hJetsV (l i j : ι) (x : E) (hx : x ∈ V) := hJets l i j x (hV hx)
  obtain ⟨u₃, hu₃, hu₃N⟩ := exists_W3p_norm_of_W2p hX ha hCoeffV hM hC₂ hJetsV h₂₂
    G₁ u₂ (scalar_datum_eq_energy hu₂Eq hG₁)
  have hU₃N : ‖u₃‖ ≤ B₂ * S := by
    refine hu₃N.trans ?_
    have h : ‖u₂‖ + ‖G₁‖ ≤ ((1 + A) * B₁ + 1) * S := by
      calc
        _ ≤ S + (1 + A) * ‖u₂‖ := by linarith [hG₁N']
        _ ≤ S + (1 + A) * (B₁ * S) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (1 + (Fintype.card ι : ℝ) * C₂ * J) * (((1 + A) * B₁ + 1) * S) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp only [B₂]; ring
  let Fx := Wkp.restrictL hX 2 Fv
  have hFxN : ‖Fx‖ ≤ S := (Wkp.norm_restrictL_le hX 2 Fv).trans hFvN
  have hCoeffX := hCoeffV.mono_measure (Measure.restrict_mono_set μ (SetLike.coe_subset_coe.2 hX))
  have hu₃Eq : HasWeakDriftEquation a b c (Wkp.firstOrder 2 u₃) (Wkp.value 2 Fx) := by
    rw [Wkp.firstOrder_succ, hu₃, firstOrder_restrict_eq]
    exact HasWeakDriftEquation.restrict hX hCoeffV hu₂Eq hG₁ (Wkp.value_restrictL_ae hX 2 Fv)
  obtain ⟨G₂, hG₂, hG₂N⟩ := exists_principal_datum_norm hb hc hM
    (fun j x hx => hB j x (hV (hX hx))) (fun x hx => hC x (hV (hX hx)))
    2 (by norm_num) Fx u₃
  have hG₂N' : ‖G₂‖ ≤ S + A * ‖u₃‖ := hG₂N.trans (add_le_add hFxN le_rfl)
  have hJetsX (l i j : ι) (x : E) (hx : x ∈ X) := hJetsV l i j x (hX hx)
  let K := 1 + (Fintype.card ι : ℝ) * C₃ * J
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hLift : ∀ (d : Wkp μ X 2 2) (G : Wkp μ X 2 1),
      (∀ v : W1p0 μ X 2, energyFormH1 a 0 0 (Wkp.firstOrder 1 d) v.val =
        ∫ x in X, Wkp.value 1 G x * W1p.value v.val x ∂μ) →
      ∃ D : Wkp μ Y 2 3, Wkp.lowerOrder 2 D = Wkp.restrictL hY 2 d ∧ ‖D‖ ≤ K * (‖d‖ + ‖G‖) :=
    fun d G h => exists_W3p_norm_of_W2p hY ha hCoeffX hM hC₃ hJetsX h₂₃ G d h
  obtain ⟨W, hW, hWN⟩ := exists_Wkp_next_of_interior_step hY ha hCoeffX 1 (by norm_num)
    hM hK hJetsX hLift G₂ u₃ (scalar_datum_eq_energy hu₃Eq hG₂)
  have hRN : ‖W‖ ≤ (1 + (Fintype.card ι : ℝ) * K * J) * (‖u₃‖ + ‖G₂‖) :=
    hWN.trans (strengthen_data_norm hK (norm_nonneg _) hM)
  have hVN : ‖u₃‖ + ‖G₂‖ ≤ ((1 + A) * B₂ + 1) * S := by
    calc
      _ ≤ S + (1 + A) * ‖u₃‖ := by linarith [hG₂N']
      _ ≤ S + (1 + A) * (B₂ * S) := by gcongr
      _ = _ := by ring
  refine ⟨W, ?_, hRN.trans ?_⟩
  · rw [Wkp.value_succ 3 W, hW, Wkp.value_succ 2, Wkp.lowerOrder_restrictL, hu₃,
      Wkp.value_succ 1, Wkp.lowerOrder_restrictL, Wkp.lowerOrder_restrictL, hu₂,
      Wkp.restrictL_restrictL, Wkp.restrictL_restrictL]
    exact Wkp.value_restrictL_ae _ 1 u
  · calc
      _ ≤ (1 + (Fintype.card ι : ℝ) * K * J) * (((1 + A) * B₂ + 1) * S) :=
        mul_le_mul_of_nonneg_left hVN (by positivity)
      _ = _ := by rw [← mul_assoc]; rfl

/-- Three nested interior steps give quantitative H⁴ regularity for a
weak equation with drift and mass and with H² forcing. The principal
forcing is rebuilt with the actual weak derivative after each step. -/
theorem exists_W4p_norm_of_weakDrift
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V X Y : Opens E}
    (hV : V ≤ Ω) (hX : X ≤ V) (hY : Y ≤ X)
    {a : E → Matrix ι ι ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    {b : E → E} (hb : ContDiff ℝ ∞ b) {c : E → ℝ} (hc : ContDiff ℝ ∞ c)
    {M C₁ C₂ C₃ : ℝ} (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hJets : ∀ (l i j : ι), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
      let q (x : E) := fderiv ℝ p x (e i)
      ∀ x ∈ Ω, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |q x| ≤ M ∧ ‖∇ q x‖ ≤ M)
    (hB : ∀ j x, x ∈ Ω → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
      ∀ i : ι, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M)
    (hC : ∀ x ∈ Ω, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
      ∀ i : ι, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M)
    (h₂₁ : W2pInteriorEstimate (μ := μ) hV a C₁)
    (h₂₂ : W2pInteriorEstimate (μ := μ) hX a C₂)
    (h₂₃ : W2pInteriorEstimate (μ := μ) hY a C₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Wkp μ Ω 2 2) (u : Wkp μ Ω 2 1),
      HasWeakDriftEquation a b c u (Wkp.value 2 F) →
      ∃ W : Wkp μ Y 2 4, Wkp.value 4 W =ᵐ[μ.restrict Y] Wkp.value 1 u ∧
        ‖W‖ ≤ C * (‖u‖ + ‖F‖) := by

  refine ⟨weakDriftH4Constant (Fintype.card ι) M C₁ C₂ C₃,
    weakDriftH4Constant_nonneg (Fintype.card ι) hM hC₁ hC₂ hC₃, ?_⟩
  exact exists_W4p_norm_of_weakDrift_uniform hV hX hY ha hcoeff hb hc hM hC₁ hC₂ hC₃
    hJets hB hC h₂₁ h₂₂ h₂₃

#print axioms weakDriftH4Constant_nonneg
#print axioms exists_W4p_norm_of_weakDrift_uniform
#print axioms exists_W4p_norm_of_weakDrift

end PLaplaceGenus.Wolff
