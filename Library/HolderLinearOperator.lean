import ConvexHolderReadings
import Proof.FoundationSupplement.TauCeti.Analysis.Holder.Bilinear

noncomputable section

open Set TauCeti
open scoped NNReal BoundedContinuousFunction

set_option backward.isDefEq.respectTransparency false
namespace PLaplaceGenus.DirichletHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : ℝ≥0} {s : Set E} {B : Set s}

local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] G
local notation "J" => dirichletGraph (F := ℝ) α s (interior s) B

local instance : NormedAddCommGroup H :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := G)
local instance : NormedSpace ℝ H := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (H →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := H) (F := ℝ)

local instance : NormedSpace ℝ (H →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Bounded projection to the actual Hessian field on the closed core. -/
def secondHolderL : J →L[ℝ] HolderSpace α s H :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      (dirichletGraph α s (interior s) B).subtypeL)

@[simp] theorem secondHolderL_apply (u : J) : secondHolderL u = u.val.2.2 := rfl

/-- The chart operator with Hölder second- and first-order coefficients, acting
on the compatible closed-core jet. -/
def holderLinearOperator (hα : α ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (A : HolderSpace α s (H →L[ℝ] ℝ)) (b : HolderSpace α s (G →L[ℝ] ℝ)) :
    J →L[ℝ] HolderSpace α s ℝ :=
  ((ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).compHolder₂ A).comp secondHolderL +
    ((ContinuousLinearMap.id ℝ (G →L[ℝ] ℝ)).compHolder₂ b).comp (firstHolderL hα hs hconv hne)

@[simp] theorem holderLinearOperator_apply (hα : α ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (A : HolderSpace α s (H →L[ℝ] ℝ)) (b : HolderSpace α s (G →L[ℝ] ℝ))
    (u : J) (x : s) :
    holderLinearOperator hα hs hconv hne A b u x = A x (u.val.2.2 x) + b x (u.val.2.1 x) := by
  simp [holderLinearOperator]

/-- On the chart interior the stored fields are the classical derivatives. -/
theorem holderLinearOperator_apply_interior (hα : α ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (A : HolderSpace α s (H →L[ℝ] ℝ)) (b : HolderSpace α s (G →L[ℝ] ℝ))
    (u : J) (x : E) (hx : x ∈ interior s) :
    let z : s := ⟨x, interior_subset hx⟩
    holderLinearOperator hα hs hconv hne A b u z =
      A z (fderiv ℝ (fderiv ℝ (domainRead s u.val.1)) x) +
        b z (fderiv ℝ (domainRead s u.val.1) x) := by
  dsimp only
  rw [holderLinearOperator_apply, dirichletGraph_fderiv α s (interior s) B u hx,
    dirichletGraph_secondFDeriv α s isOpen_interior B u hx,
    domainRead_of_mem _ _ (interior_subset hx), domainRead_of_mem _ _ (interior_subset hx),
    HolderSpace.toBoundedContinuousFunction_apply]

private theorem norm_secondHolderL_le : ‖(secondHolderL : J →L[ℝ] HolderSpace α s H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro u
  rw [secondHolderL_apply, one_mul]
  exact (norm_snd_le u.val.2).trans (norm_snd_le u.val)

omit [NormedSpace ℝ E] in
private theorem norm_evaluationHolderL_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : HolderSpace α s (F →L[ℝ] ℝ)) :
    ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)).compHolder₂ c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) (ContinuousLinearMap.norm_id_compHolder₂_apply_le c)

theorem norm_holderLinearOperator_le (hα : α ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (A : HolderSpace α s (H →L[ℝ] ℝ)) (b : HolderSpace α s (G →L[ℝ] ℝ)) :
    ‖holderLinearOperator (B := B) hα hs hconv hne A b‖ ≤ ‖A‖ + 4 * ‖b‖ := by
  let aL : HolderSpace α s H →L[ℝ] HolderSpace α s ℝ :=
    (ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).compHolder₂ A
  let bL : HolderSpace α s G →L[ℝ] HolderSpace α s ℝ :=
    (ContinuousLinearMap.id ℝ (G →L[ℝ] ℝ)).compHolder₂ b
  let D₂ : J →L[ℝ] HolderSpace α s H := secondHolderL
  let D₁ : J →L[ℝ] HolderSpace α s G := firstHolderL hα hs hconv hne
  have ha : ‖aL‖ ≤ ‖A‖ := norm_evaluationHolderL_le A
  have hb : ‖bL‖ ≤ ‖b‖ := norm_evaluationHolderL_le b
  have h₂ : ‖D₂‖ ≤ 1 := norm_secondHolderL_le
  have h₁ : ‖D₁‖ ≤ 4 := norm_firstHolderL_le hα hs hconv hne
  change ‖aL.comp D₂ + bL.comp D₁‖ ≤ _
  calc
    _ ≤ ‖aL.comp D₂‖ + ‖bL.comp D₁‖ := norm_add_le _ _
    _ ≤ ‖aL‖ * ‖D₂‖ + ‖bL‖ * ‖D₁‖ :=
      add_le_add (aL.opNorm_comp_le D₂) (bL.opNorm_comp_le D₁)
    _ ≤ ‖A‖ * 1 + ‖b‖ * 4 :=
      add_le_add (mul_le_mul ha h₂ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hb h₁ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [mul_one, mul_comm ‖b‖]

end PLaplaceGenus.DirichletHolder
