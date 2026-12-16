module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Banach

open Set
open scoped NNReal

namespace PLaplaceGenus

/-- A closed linear graph whose first coordinate is controlled by the second
has a closed second-coordinate image. The graph may represent an unbounded
operator on its ambient domain. -/
public theorem isClosed_weightedGradient_image
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Γ : Submodule ℝ (X × H)) (hΓ : IsClosed (Γ : Set (X × H)))
    (C : ℝ≥0) (hcoercive : ∀ z : Γ, ‖z.val.1‖ ≤ (C : ℝ) * ‖z.val.2‖) :
    IsClosed {y : H | ∃ x : X, (x, y) ∈ Γ} := by
  let : CompleteSpace Γ := hΓ.completeSpace_coe
  let P : Γ →L[ℝ] H := (ContinuousLinearMap.snd ℝ X H).comp Γ.subtypeL
  have hbound (z : Γ) : ‖z‖ ≤ (max C 1 : ℝ≥0) * ‖P z‖ := by
    change ‖z.val‖ ≤ (max C 1 : ℝ≥0) * ‖z.val.2‖
    rw [Prod.norm_def]
    apply max_le
    · exact (hcoercive z).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_left C 1) (norm_nonneg _))
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ (max C 1 : ℝ≥0) by exact_mod_cast le_max_right C 1) (norm_nonneg z.val.2)
  have hc : IsClosed (range P) := (P.antilipschitz_of_bound hbound).isClosed_range P.uniformContinuous
  convert hc using 1
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.val.1, z.property⟩

/-- Closed local restriction identities cut out a closed weighted-gradient
graph, including an independently specified closed domain condition. -/
public theorem isClosed_weightedGradient_graph
    {X H ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X))
    (A : ∀ i, X →L[ℝ] Y i) (B : ∀ i, H →L[ℝ] Y i) :
    IsClosed {z : X × H | z.1 ∈ S ∧ ∀ i, A i z.1 = B i z.2} := by
  have hS' : IsClosed {z : X × H | z.1 ∈ S} := hS.preimage continuous_fst
  have hloc (i : ι) : IsClosed {z : X × H | A i z.1 = B i z.2} :=
    isClosed_eq ((A i).continuous.comp continuous_fst) ((B i).continuous.comp continuous_snd)
  convert hS'.inter (isClosed_iInter hloc) using 1
  ext z
  simp

/-- A closed domain and a family of local weighted-gradient
identities define a closed image, provided the global coercive estimate holds
on the resulting graph. -/
public theorem isClosed_weightedGradient_image_of_localRestrictions
    {X H ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X))
    (A : ∀ i, X →L[ℝ] Y i) (B : ∀ i, H →L[ℝ] Y i)
    (C : ℝ≥0)
    (hcoercive : ∀ x y, x ∈ S → (∀ i, A i x = B i y) →
      ‖x‖ ≤ (C : ℝ) * ‖y‖) :
    IsClosed {y : H | ∃ x : X, x ∈ S ∧ ∀ i, A i x = B i y} := by
  let fst : X × H →ₗ[ℝ] X := (LinearMap.fst ℝ X H)
  let snd : X × H →ₗ[ℝ] H := (LinearMap.snd ℝ X H)
  let Γ : Submodule ℝ (X × H) :=
    S.comap fst ⊓ ⨅ i, ((A i).toLinearMap.comp fst - (B i).toLinearMap.comp snd).ker
  have hmem (z : X × H) : z ∈ Γ ↔ z.1 ∈ S ∧ ∀ i, A i z.1 = B i z.2 := by
    simp [Γ, fst, snd, sub_eq_zero]
  have hclosed : IsClosed (Γ : Set (X × H)) := by
    convert isClosed_weightedGradient_graph S hS A B using 1
    ext z
    exact hmem z
  have hc (z : Γ) : ‖z.val.1‖ ≤ (C : ℝ) * ‖z.val.2‖ := by
    have hz := (hmem z.val).mp z.property
    exact hcoercive z.val.1 z.val.2 hz.1 hz.2
  have result := isClosed_weightedGradient_image Γ hclosed C hc
  convert result using 1
  ext y
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun x => (hmem (x, y)).symm

#print axioms isClosed_weightedGradient_image_of_localRestrictions
#print axioms isClosed_weightedGradient_image
#print axioms isClosed_weightedGradient_graph

end PLaplaceGenus
