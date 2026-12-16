import ClosedHolderJets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology

noncomputable section

open Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

set_option backward.isDefEq.respectTransparency false

namespace PLaplaceGenus.DirichletHolder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded derivative on an open convex part controls the Lipschitz norm on
its closure, provided the original field is continuous there. -/
theorem lipschitzWith_of_closed_derivative {s U : Set E} (hU : Convex ℝ U) (hUs : U ⊆ s)
    (hs : closure U = s) (f : s →ᵇ F) (D : s →ᵇ (E →L[ℝ] F))
    (hD : ∀ x ∈ U, HasFDerivAt (domainRead s f) (domainRead s D x) x) :
    LipschitzWith ‖D‖₊ f := by
  have h : LipschitzOnWith ‖D‖₊ (domainRead s f) U :=
    hU.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := domainRead s D)
      (fun x hx => (hD x hx).hasFDerivWithinAt)
      (fun x hx => by
        rw [domainRead_of_mem _ _ (hUs hx)]
        exact_mod_cast D.norm_coe_le_norm _)
  have hc := h.closure (by rw [hs]; exact continuousOn_domainRead s f)
  rw [hs] at hc
  intro x y
  simpa only [domainRead_of_mem _ _ x.property, domainRead_of_mem _ _ y.property,
      Subtype.edist_eq] using hc x.property y.property

variable {α : ℝ≥0} {s : Set E} {B : Set s}

/-- The value field is Lipschitz, with constant at most the norm of its derivative field. -/
theorem value_lipschitzWith (hs : IsClosed s) (hconv : Convex ℝ s)
    (hne : (interior s).Nonempty) (J : dirichletGraph (F := F) α s (interior s) B) :
    LipschitzWith ‖J.val.2.1‖₊ J.val.1 :=
  lipschitzWith_of_closed_derivative hconv.interior interior_subset
    ((hconv.closure_interior_eq_closure_of_nonempty_interior hne).trans hs.closure_eq)
    J.val.1 J.val.2.1 J.property.1

/-- The gradient field is Lipschitz on the closed core, with a constant bounded
by the full Hölder norm of the Hessian. -/
theorem first_lipschitzWith (hs : IsClosed s) (hconv : Convex ℝ s)
    (hne : (interior s).Nonempty) (J : dirichletGraph (F := F) α s (interior s) B) :
    LipschitzWith ‖J.val.2.2‖₊ J.val.2.1 := by
  have h := lipschitzWith_of_closed_derivative hconv.interior interior_subset
    ((hconv.closure_interior_eq_closure_of_nonempty_interior hne).trans hs.closure_eq)
    J.val.2.1 J.val.2.2.toBoundedContinuousFunction J.property.2.1
  exact h.weaken (by exact_mod_cast J.val.2.2.norm_toBoundedContinuousFunction_le)

private theorem holderWith_of_bounded_lipschitz {X : Type*} [MetricSpace X]
    {Y : Type*} [NormedAddCommGroup Y] {β K : ℝ≥0} (hβ : β ≤ 1)
    (f : X →ᵇ Y) (hf : ‖f‖ ≤ K) (hL : LipschitzWith K f) : HolderWith (3 * K) β f := by
  intro x y
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ β.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  change dist (f x) (f y) ≤ ((3 * K : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ)
  have hβr : (β : ℝ) ≤ 1 := by exact_mod_cast hβ
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hpow : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg (dist_nonneg) _
  push_cast
  by_cases hd : dist x y ≤ 1
  · have hr : dist x y ≤ dist x y ^ (β : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd β.coe_nonneg hβr
    calc
      dist (f x) (f y) ≤ (K : ℝ) * dist x y := hL.dist_le_mul _ _
      _ ≤ (K : ℝ) * dist x y ^ (β : ℝ) := mul_le_mul_of_nonneg_left hr hK
      _ ≤ 3 * (K : ℝ) * dist x y ^ (β : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hpow
  · have hr : 1 ≤ dist x y ^ (β : ℝ) := Real.one_le_rpow (le_of_not_ge hd) β.coe_nonneg
    calc
      dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ (K : ℝ) + K :=
        add_le_add ((f.norm_coe_le_norm x).trans hf) ((f.norm_coe_le_norm y).trans hf)
      _ ≤ (3 * (K : ℝ)) * 1 := by linarith
      _ ≤ 3 * (K : ℝ) * dist x y ^ (β : ℝ) :=
        mul_le_mul_of_nonneg_left hr (by positivity)

/-- Bounded continuous value and gradient projections land in any Hölder exponent
at most one. This bound uses boundedness of the fields rather than the core diameter. -/
theorem value_holderWith {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (J : dirichletGraph (F := F) α s (interior s) B) :
    HolderWith (3 * ‖J‖₊) β J.val.1 :=
  holderWith_of_bounded_lipschitz hβ J.val.1 (norm_fst_le J.val)
    ((value_lipschitzWith hs hconv hne J).weaken
      (by exact_mod_cast (norm_fst_le J.val.2).trans (norm_snd_le J.val)))

theorem first_holderWith {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (J : dirichletGraph (F := F) α s (interior s) B) :
    HolderWith (3 * ‖J‖₊) β J.val.2.1 :=
  holderWith_of_bounded_lipschitz hβ J.val.2.1
    ((norm_fst_le J.val.2).trans (norm_snd_le J.val))
    ((first_lipschitzWith hs hconv hne J).weaken
      (by exact_mod_cast (norm_snd_le J.val.2).trans (norm_snd_le J.val)))

private def valueHolder {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (J : dirichletGraph (F := F) α s (interior s) B) : TauCeti.HolderSpace β s F :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction J.val.1 (value_holderWith hβ hs hconv hne J).memHolder

private def firstHolder {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (J : dirichletGraph (F := F) α s (interior s) B) : TauCeti.HolderSpace β s (E →L[ℝ] F) :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction J.val.2.1 (first_holderWith hβ hs hconv hne J).memHolder

/-- Bounded linear reading of the value field into a lower-order Hölder space. -/
def valueHolderL {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty) :
    dirichletGraph (F := F) α s (interior s) B →L[ℝ] TauCeti.HolderSpace β s F :=
  LinearMap.mkContinuous
    { toFun := valueHolder hβ hs hconv hne
      map_add' := fun J K => TauCeti.HolderSpace.ext fun x => by simp [valueHolder]
      map_smul' := fun c J => TauCeti.HolderSpace.ext fun x => by simp [valueHolder] }
    4 (fun J => by
      have h := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith
        (f := valueHolder hβ hs hconv hne J) (M := ‖J‖) (norm_nonneg J)
        (fun x => by
          change ‖J.val.1 x‖ ≤ ‖J.val‖
          exact (J.val.1.norm_coe_le_norm x).trans (norm_fst_le J.val))
        (value_holderWith hβ hs hconv hne J)
      rw [show 4 * ‖J‖ = ‖J‖ + ((3 * ‖J‖₊ : ℝ≥0) : ℝ) by push_cast; ring]
      exact h)

/-- Bounded linear reading of the gradient into a lower-order Hölder space. -/
def firstHolderL {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty) :
    dirichletGraph (F := F) α s (interior s) B →L[ℝ] TauCeti.HolderSpace β s (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := firstHolder hβ hs hconv hne
      map_add' := fun J K => TauCeti.HolderSpace.ext fun x => by simp [firstHolder]
      map_smul' := fun c J => TauCeti.HolderSpace.ext fun x => by simp [firstHolder] }
    4 (fun J => by
      have h := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith
        (f := firstHolder hβ hs hconv hne J) (M := ‖J‖) (norm_nonneg J)
        (fun x => by
          change ‖J.val.2.1 x‖ ≤ ‖J.val‖
          exact (J.val.2.1.norm_coe_le_norm x).trans
            ((norm_fst_le J.val.2).trans (norm_snd_le J.val)))
        (first_holderWith hβ hs hconv hne J)
      rw [show 4 * ‖J‖ = ‖J‖ + ((3 * ‖J‖₊ : ℝ≥0) : ℝ) by push_cast; ring]
      exact h)

@[simp] theorem valueHolderL_apply {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (J : dirichletGraph (F := F) α s (interior s) B) (x : s) :
    valueHolderL hβ hs hconv hne J x = J.val.1 x := rfl

@[simp] theorem firstHolderL_apply {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty)
    (J : dirichletGraph (F := F) α s (interior s) B) (x : s) :
    firstHolderL hβ hs hconv hne J x = J.val.2.1 x := rfl

theorem norm_valueHolderL_le {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty) :
    ‖valueHolderL (F := F) (α := α) (B := B) hβ hs hconv hne‖ ≤ 4 := by
  unfold valueHolderL
  apply LinearMap.mkContinuous_norm_le
  norm_num

theorem norm_firstHolderL_le {β : ℝ≥0} (hβ : β ≤ 1) (hs : IsClosed s)
    (hconv : Convex ℝ s) (hne : (interior s).Nonempty) :
    ‖firstHolderL (F := F) (α := α) (B := B) hβ hs hconv hne‖ ≤ 4 := by
  unfold firstHolderL
  apply LinearMap.mkContinuous_norm_le
  norm_num

end PLaplaceGenus.DirichletHolder
