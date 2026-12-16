module

public import PlanarH3Multiplication
public import WolffH3RadialApproximation
import Mathlib.MeasureTheory.Measure.OpenPos

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal NNReal ContDiff BigOperators InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

local notation "D" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens D}

local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure D) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

private theorem upper_bound_on_open_of_ae {f : D → ℝ} (hf : Continuous f) {A : ℝ}
    (h : ∀ᵐ x ∂ν, f x ≤ A) (x : D) (hx : x ∈ Ω) : f x ≤ A := by
  have ho : IsOpen ((Ω : Set D) ∩ {y | A < f y}) :=
    Ω.isOpen.inter (isOpen_lt continuous_const hf)
  have hμ : (volume : Measure D) ((Ω : Set D) ∩ {y | A < f y}) = 0 := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff] at h
    have hsubset : (Ω : Set D) ∩ {y | A < f y} ⊆ {y | ¬ (y ∈ Ω → f y ≤ A)} :=
      fun y hy h' => (not_le_of_gt hy.2) (h' hy.1)
    exact le_antisymm ((measure_mono hsubset).trans_eq h) bot_le
  by_contra! hbad
  have : x ∈ (∅ : Set D) := ho.eq_empty_of_measure_zero hμ ▸ (show x ∈ _ from ⟨hx, hbad⟩)
  exact this

private def coordL (b : OrthonormalBasis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  innerSL ℝ (b i)

private theorem coordL_apply (b : OrthonormalBasis ι ℝ E) (i : ι) (x : E) :
    coordL b i x = b.repr x i := by
  rw [coordL, innerSL_apply_apply, b.repr_apply_apply]

private theorem norm_vector_jet_le_sum_coords (b : OrthonormalBasis ι ℝ E)
    (g : D → E) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ n g x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ n (coordL b i ∘ g) x‖ := by
  let G (i : ι) (y : D) := (coordL b i (g y)) • b i
  let lift (i : ι) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  have hG (i : ι) : ContDiff ℝ ∞ (G i) :=
    ((coordL b i).contDiff.comp hg).smul contDiff_const
  have hsum : g = (fun y => ∑ i, G i y) := by
    funext y
    simp only [G, coordL_apply, b.sum_repr]
  calc
    ‖iteratedFDeriv ℝ n g x‖ ≤ ∑ i, ‖iteratedFDeriv ℝ n (G i) x‖ := by
      rw [hsum, iteratedFDeriv_sum (fun i _ => (hG i).of_le (by simp)), Finset.sum_apply]
      exact norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hcomp (y : D) : G i y = lift i ((coordL b i ∘ g) y) := by
        simp [G, lift]
      rw [funext hcomp]
      have hL : ‖lift i‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro t
        simp [lift, norm_smul, b.norm_eq_one]
      exact ((lift i).norm_iteratedFDeriv_comp_left
        (((coordL b i).contDiff.comp hg).contDiffAt) (by simp)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Smooth coordinate representatives have uniform pointwise low jets and
L² high jets controlled by the maximum of their canonical H³ norms. -/
theorem exists_H3_vector_jet_bound {α : ℝ≥0}
    (T : Wkp volume Ω 2 2 →L[ℝ] HolderSpace α (closure (Ω : Set D)) ℝ)
    (hT : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x)
    (b : OrthonormalBasis ι ℝ E) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : ι → V) (g : D → E), ContDiff ℝ ∞ g →
      (∀ i, (val (u i) : D → ℝ) =ᵐ[ν] fun x => b.repr (g x) i) →
      (∀ x ∈ Ω, ‖g x‖ ≤ A * ‖u‖ ∧ ‖iteratedFDeriv ℝ 1 g x‖ ≤ A * ‖u‖) ∧
      ∀ n ∈ ({2,3} : Set ℕ),
        MemLp (iteratedFDeriv ℝ n g) 2 ν ∧ lpNorm (iteratedFDeriv ℝ n g) 2 ν ≤ A * ‖u‖ := by
  obtain ⟨C, hC, hcb⟩ := exists_h3_smooth_C1_bound T hT
  let A := 1 + (Fintype.card ι : ℝ) * (C + 1)
  have hcard₀ : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hcard : (Fintype.card ι : ℝ) ≤ A := by
    dsimp [A]
    nlinarith [mul_nonneg hcard₀ hC]
  have hcardC : (Fintype.card ι : ℝ) * C ≤ A := by
    dsimp [A]
    nlinarith
  refine ⟨A, le_add_of_nonneg_right (by positivity), ?_⟩
  intro u g hg hu
  let f (i : ι) : D → ℝ := coordL b i ∘ g
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := (coordL b i).contDiff.comp hg
  have hv (i : ι) : (val (u i) : D → ℝ) =ᵐ[ν] f i := by
    filter_upwards [hu i] with x hx
    exact hx.trans (coordL_apply b i (g x)).symm
  have h₀ (i : ι) : ∀ᵐ x ∂ν, ‖f i x‖ ≤ C * ‖u‖ :=
    (hcb (u i) (f i) (hf i) (hv i)).mono fun x hx =>
      hx.1.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) hC)
  have h₁ (i : ι) : ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ 1 (f i) x‖ ≤ C * ‖u‖ :=
    (hcb (u i) (f i) (hf i) (hv i)).mono fun x hx => by
      rw [norm_iteratedFDeriv_one]
      exact hx.2.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) hC)
  constructor
  · intro x hx
    have hpt (n : ℕ) (hn : n ≤ 1) : ‖iteratedFDeriv ℝ n g x‖ ≤ A * ‖u‖ := by
      refine (norm_vector_jet_le_sum_coords b g hg n x).trans ?_
      calc
        _ ≤ ∑ i : ι, C * ‖u‖ := Finset.sum_le_sum fun i _ => by
          interval_cases n
          · rw [norm_iteratedFDeriv_zero]
            exact upper_bound_on_open_of_ae (hf i).continuous.norm (h₀ i) x hx
          · exact upper_bound_on_open_of_ae
              ((hf i).continuous_iteratedFDeriv (by simp)).norm (h₁ i) x hx
        _ = (Fintype.card ι : ℝ) * C * ‖u‖ := by simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcardC (norm_nonneg _)
    exact ⟨by simpa only [norm_iteratedFDeriv_zero] using hpt 0 (by simp), hpt 1 le_rfl⟩
  · intro n hn
    have hn' : n ≤ 3 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hn
      omega
    have hmem (i : ι) : MemLp (iteratedFDeriv ℝ n (f i)) 2 ν :=
      Wkp.memLp_iteratedFDeriv_of_contDiffOn 3 (u i) ((hf i).of_le (by simp)).contDiffOn (hv i) n hn'
    have hmemN (i : ι) : MemLp (fun x => ‖iteratedFDeriv ℝ n (f i) x‖) 2 ν := (hmem i).norm
    have hnorm (i : ι) : lpNorm (fun x => ‖iteratedFDeriv ℝ n (f i) x‖) 2 ν ≤ ‖u‖ := by
      rw [lpNorm_norm (hmem i).aestronglyMeasurable]
      exact (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 3 (u i)
        ((hf i).of_le (by simp)).contDiffOn (hv i) n hn').trans (norm_le_pi_norm u i)
    let S (x : D) := ∑ i, ‖iteratedFDeriv ℝ n (f i) x‖
    have hS : MemLp S 2 ν := memLp_finsetSum _ (fun i _ => hmemN i)
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ n g) ν :=
      (hg.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))).aestronglyMeasurable
    have hpt : ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ n g x‖ ≤ S x :=
      ae_of_all _ (norm_vector_jet_le_sum_coords b g hg n)
    have hgm := hS.mono' hmeas hpt
    refine ⟨hgm, ?_⟩
    have hp := ENNReal.toReal_mono hS.eLpNorm_ne_top (eLpNorm_mono_ae_real hmeas hpt)
    change lpNorm (iteratedFDeriv ℝ n g) 2 ν ≤ lpNorm S 2 ν at hp
    refine hp.trans ?_
    have hsum := lpNorm_sum_le (s := Finset.univ) (fun i _ => hmemN i)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hsEq : S = ∑ i, (fun x => ‖iteratedFDeriv ℝ n (f i) x‖) := by
      funext x
      simp only [S, Finset.sum_apply]
    rw [← hsEq] at hsum
    calc
      lpNorm S 2 ν ≤ ∑ i, lpNorm (fun x => ‖iteratedFDeriv ℝ n (f i) x‖) 2 ν := hsum
      _ ≤ ∑ _i : ι, ‖u‖ := Finset.sum_le_sum fun i _ => hnorm i
      _ ≤ A * ‖u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)

#print axioms exists_H3_vector_jet_bound
end PLaplaceGenus.Wolff
