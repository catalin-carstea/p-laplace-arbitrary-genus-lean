import Proof.WolffPhysicalProfileNormalization
import Proof.WolffResidualSmoothMultiplier
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section

open Function Matrix Set
open scoped ContDiff Matrix Topology

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "X" => (Plane × ℝ)

/-- The exact scalar multiplier in the normalized background equation is
the fast evaluation of a smooth periodic joint function on a compact
slow window for sufficiently small wavelengths. -/
theorem exists_modulatedResidual_multiplier {p : ℝ} (hp : 1 < p)
    (b θ : Plane → ℝ) (D : Plane → Mat₂)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hD : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun q => D q i j))
    {K : Set Plane} (hK : IsCompact K) :
    let κ := Real.sqrt (p-1)
    let Q := modulatedAdaptedJointJacobian hp θ D
    ∃ ε : ℝ, 0 < ε ∧ ∃ S : ℝ × X → ℝ, ContDiff ℝ (⊤ : ℕ∞) S ∧
      (∀ h q, Periodic (fun s => S (h,q,s)) (period p)) ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ K,
        S (h,q,q 1/h) =
          Real.exp ((p-1)*(q 0 - euclideanModulatedAdaptation hp h b θ q 0)/h) /
            (κ * (Q (h,q,q 1/h)).det) := by
  intro κ Q
  have hκ : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hDcont : Continuous D := continuous_pi fun i => continuous_pi fun j => (hD i j).continuous
  obtain ⟨ε,r,hε,hr,hgap⟩ := exists_det_gap_modulatedAdaptedJointJacobian hp θ D hK
    hDcont.continuousOn
  obtain ⟨c,hc,hcread⟩ := exists_smooth_reciprocal (mul_pos hκ hr)
  let L (z : ℝ × X) := b z.2.1 + Real.log (amplitude hp (z.2.2 + θ z.2.1))
  let S (z : ℝ × X) := Real.exp (-(p-1) * L z) * c (κ * (Q z).det)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    (hb.comp contDiff_snd.fst).add
      ((((amplitude_smooth hp).of_le le_top).comp
        (contDiff_snd.snd.add (hθ.comp contDiff_snd.fst))).log
        (fun z => (amplitude_pos hp (z.2.2 + θ z.2.1)).ne'))
  have hQ (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z => Q z i j) :=
    contDiff_modulatedAdaptedJointJacobian hp θ hθ D hD i j
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun z => (Q z).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((hQ 0 0).mul (hQ 1 1)).sub ((hQ 0 1).mul (hQ 1 0))
  have hS : ContDiff ℝ (⊤ : ℕ∞) S :=
    (Real.contDiff_exp.comp (contDiff_const.mul hL)).mul (hc.comp (contDiff_const.mul hdet))
  refine ⟨ε,hε,S,hS,?_,?_⟩
  · intro h q s
    have hshift : s + period p + θ q = s + θ q + period p := by ring
    have hQper : Q (h,q,s + period p) = Q (h,q,s) :=
      periodic_modulatedAdaptedJointJacobian hp θ D h q s
    simp only [S,L,hshift,amplitude_periodic hp,hQper]
  · intro h hh q hq
    have hread : c (κ * (Q (h,q,q 1/h)).det) = (κ * (Q (h,q,q 1/h)).det)⁻¹ := by
      apply hcread
      rw [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hgap h hh q hq (q 1/h)) hκ.le).trans (le_abs_self _)
    have hlog : (q 0 - euclideanModulatedAdaptation hp h b θ q 0) / h = -L (h,q,q 1/h) := by
      apply Real.exp_injective
      unfold L
      rw [exp_sub_euclideanModulatedAdaptation hp hh.1.ne', Real.exp_neg, Real.exp_add,
        Real.exp_log (amplitude_pos hp _)]
    change Real.exp (-(p-1) * L (h,q,q 1/h)) * c (κ * (Q (h,q,q 1/h)).det) = _
    have he : (p-1)*(q 0 - euclideanModulatedAdaptation hp h b θ q 0)/h =
        -(p-1) * L (h,q,q 1/h) := by
      rw [mul_div_assoc,hlog,mul_neg,neg_mul]
    rw [hread, he]
    rfl

/-- Normalize a finite family of residuals at one positive wavelength
threshold and retain the vanishing wavelength derivatives. -/
theorem exists_finite_modulatedResidual_normalization {ι : Type*} [Finite ι]
    {p : ℝ} (hp : 1 < p)
    (b θ : ι → Plane → ℝ) (D : ι → Plane → Mat₂)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (hD : ∀ i j k, ContDiff ℝ (⊤ : ℕ∞) (fun q => D i q j k))
    (f : ι → ℝ × X → ℝ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hper : ∀ i h q, Periodic (fun s => f i (h,q,s)) (period p))
    (U K : ι → Set Plane) (hK : ∀ i, IsCompact (K i)) (N : ℕ)
    (hzero : ∀ i q, q ∈ U i → ∀ s n, n ≤ N → iteratedDeriv n (fun h => f i (h,q,s)) 0 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ σ : ι → ℝ × X → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (σ i * f i)) ∧
      (∀ i h q, Periodic (fun s => (σ i * f i) (h,q,s)) (period p)) ∧
      (∀ i q, q ∈ U i → ∀ s n, n ≤ N →
        iteratedDeriv n (fun h => (σ i * f i) (h,q,s)) 0 = 0) ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ K i →
        σ i (h,q,q 1/h) =
          Real.exp ((p-1)*(q 0 - euclideanModulatedAdaptation hp h (b i) (θ i) q 0)/h) /
            (Real.sqrt (p-1) * (modulatedAdaptedJointJacobian hp (θ i) (D i) (h,q,q 1/h)).det) := by
  classical
  choose ε hε σ hσ hσp hread using fun i =>
    exists_modulatedResidual_multiplier hp (b i) (θ i) (D i) (hb i) (hθ i) (hD i) (hK i)
  have hwin (i : ι) : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc (0 : ℝ) (ε i) :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨ε i,hε i,Subset.rfl⟩
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h ∈ Ioc (0 : ℝ) (ε i) :=
    Filter.eventually_all.mpr hwin
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hAll
  refine ⟨min δ 1,lt_min hδ zero_lt_one,min_le_right _ _,σ,fun i => (hσ i).mul (hf i),
    fun i h q => (hσp i h q).mul (hper i h q),?_,fun h hh i q hq =>
      hread i h (hsub ⟨hh.1,hh.2.trans (min_le_left _ _)⟩ i) q hq⟩
  intro i q hq s n hn
  have hk (F : ℝ × X → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
      ContDiffAt ℝ n (fun h => F (h,q,s)) 0 :=
    ((hF.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  exact iteratedDeriv_mul_eq_zero_of_right_jet (hk (σ i) (hσ i)) (hk (f i) (hf i))
    (fun d hd => hzero i q hq s d (hd.trans hn))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_modulatedResidual_multiplier
#print axioms PLaplaceGenus.Wolff.exists_finite_modulatedResidual_normalization
