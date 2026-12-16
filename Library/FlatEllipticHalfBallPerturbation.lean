import FlatEllipticHalfBallOperator
import ConvexHolderReadings

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Function Set Matrix Metric TauCeti
open scoped ContDiff NNReal Topology BigOperators

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] D

local instance : NormedAddCommGroup H := ContinuousLinearMap.toNormedAddCommGroup
local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup
local instance : SeminormedAddCommGroup (H →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ H ℝ _ _ _ _ _ _ (RingHom.id ℝ) _
local instance {α : ℝ≥0} {k : Fin 2} {R : ℝ} :
    NormedAddCommGroup (FlatHalfBallJets α k R) := normedAddCommGroup_dirichletGraph _ _ _ _
local instance {α : ℝ≥0} {k : Fin 2} {R : ℝ} :
    NormedSpace ℝ (FlatHalfBallJets α k R) := normedSpace_dirichletGraph _ _ _ _

theorem convex_flatHalfBallCore (k : Fin 2) (R : ℝ) :
    Convex ℝ (flatHalfBallCore k R) :=
  (convex_closedBall _ _).inter ((convex_Ici (0 : ℝ)).linear_preimage (flatCoordinateL k).toLinearMap)

theorem interior_flatHalfBallCore (k : Fin 2) {R : ℝ} (hR : 0 < R) :
    interior (flatHalfBallCore k R) = flatHalfBallOpen k R := by
  let l := flatCoordinateL k
  have hl : Surjective l := fun t => ⟨EuclideanSpace.single k t, by simp [l, flatCoordinateL]⟩
  change interior (closedBall (0 : E) R ∩ l ⁻¹' Ici 0) = _
  rw [interior_inter, interior_closedBall _ hR.ne',
    ← (l.isOpenMap hl).preimage_interior_eq_interior_preimage l.continuous, interior_Ici]
  rfl

theorem interior_flatHalfBallCore_nonempty (k : Fin 2) {R : ℝ} (hR : 0 < R) :
    (interior (flatHalfBallCore k R)).Nonempty := by
  rw [interior_flatHalfBallCore k hR]
  refine ⟨EuclideanSpace.single k (R / 2), ?_, ?_⟩
  · rw [mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < R / 2)]
    linarith
  · change 0 < EuclideanSpace.single k (R / 2) k
    simpa using (half_pos hR)

private def flatHalfBallIntoInteriorGraphL {α : ℝ≥0} {k : Fin 2} {R : ℝ} (hR : 0 < R) :
    FlatHalfBallJets α k R →L[ℝ] dirichletGraph (F := ℝ) α
      (flatHalfBallCore k R) (interior (flatHalfBallCore k R))
      {x : flatHalfBallCore k R | (x : E) k = 0} :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.val, by
        rw [interior_flatHalfBallCore k hR]
        exact u.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    1 (fun u => by simp)

private theorem norm_flatHalfBallIntoInteriorGraphL_le
    {α : ℝ≥0} {k : Fin 2} {R : ℝ} (hR : 0 < R) :
    ‖flatHalfBallIntoInteriorGraphL (α := α) (k := k) hR‖ ≤ 1 := by
  unfold flatHalfBallIntoInteriorGraphL
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The first jet, promoted to a Hölder field by the second derivative bound. -/
def flatHalfBallFirstHolderL {α : ℝ≥0} {k : Fin 2} {R : ℝ} (hα : α ≤ 1) (hR : 0 < R) :
    FlatHalfBallJets α k R →L[ℝ] HolderSpace α (flatHalfBallCore k R) D :=
  (firstHolderL hα (isCompact_flatHalfBallCore k R).isClosed
    (convex_flatHalfBallCore k R) (interior_flatHalfBallCore_nonempty k hR)).comp
      (flatHalfBallIntoInteriorGraphL hR)

@[simp] theorem flatHalfBallFirstHolderL_apply {α : ℝ≥0} {k : Fin 2} {R : ℝ}
    (hα : α ≤ 1) (hR : 0 < R) (u : FlatHalfBallJets α k R) (x : flatHalfBallCore k R) :
    flatHalfBallFirstHolderL hα hR u x = u.val.2.1 x :=
  rfl

theorem norm_flatHalfBallFirstHolderL_le {α : ℝ≥0} {k : Fin 2} {R : ℝ} (hα : α ≤ 1)
    (hR : 0 < R) :
    ‖flatHalfBallFirstHolderL (α := α) (k := k) hα hR‖ ≤ 4 := by
  unfold flatHalfBallFirstHolderL
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ 4 * 1 := mul_le_mul (norm_firstHolderL_le hα _ _ _)
      (norm_flatHalfBallIntoInteriorGraphL_le hR) (norm_nonneg _) (by norm_num)
    _ = 4 := mul_one _

theorem norm_flatHalfBallHessianL_le {α : ℝ≥0} {k : Fin 2} {R : ℝ} :
    ‖flatHalfBallHessianL (α := α) (k := k) (R := R)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact (norm_snd_le u.val.2).trans (norm_snd_le u.val)

private def v (i : Fin 2) : E := EuclideanSpace.single i 1

private def evaluateFirstL (i : Fin 2) : D →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (v i)

private def evaluateSecondL (i j : Fin 2) : H →L[ℝ] ℝ :=
  (evaluateFirstL j).comp (ContinuousLinearMap.apply ℝ D (v i))

private theorem norm_v (i : Fin 2) : ‖v i‖ = 1 := by simp [v, PiLp.norm_single]

private theorem norm_evaluateFirstL_le (i : Fin 2) : ‖evaluateFirstL i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  change ‖w (v i)‖ ≤ 1 * ‖w‖
  simpa [norm_v] using w.le_opNorm (v i)

private theorem norm_evaluateSecondL_le (i j : Fin 2) : ‖evaluateSecondL i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  change ‖w (v i) (v j)‖ ≤ 1 * ‖w‖
  exact (((w (v i)).le_opNorm (v j)).trans ((mul_le_mul_of_nonneg_right
    (w.le_opNorm (v i)) (norm_nonneg _)))).trans_eq (by rw [norm_v, norm_v]; ring)

private abbrev Field (α : ℝ≥0) (k : Fin 2) (R : ℝ) :=
  HolderSpace α (flatHalfBallCore k R) ℝ

private def principalTermL {α : ℝ≥0} {k : Fin 2} {R : ℝ}
    (a : Field α k R) (i j : Fin 2) : FlatHalfBallJets α k R →L[ℝ] Field α k R :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compHolder₂ a).comp
    ((HolderSpace.compLeftL (evaluateSecondL i j)).comp flatHalfBallHessianL)

private def driftTermL {α : ℝ≥0} {k : Fin 2} {R : ℝ} (hα : α ≤ 1) (hR : 0 < R)
    (b : Field α k R) (i : Fin 2) : FlatHalfBallJets α k R →L[ℝ] Field α k R :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compHolder₂ b).comp
    ((HolderSpace.compLeftL (evaluateFirstL i)).comp (flatHalfBallFirstHolderL hα hR))

/-- A Hölder principal perturbation and a Hölder drift on the fixed jet graph. -/
def flatHalfBallPerturbationL {α : ℝ≥0} {k : Fin 2} {R : ℝ} (hα : α ≤ 1) (hR : 0 < R)
    (a : Fin 2 → Fin 2 → Field α k R) (b : Fin 2 → Field α k R) :
    FlatHalfBallJets α k R →L[ℝ] Field α k R :=
  (∑ i, ∑ j, principalTermL (a i j) i j) +
  (∑ i, driftTermL hα hR (b i) i)

@[simp] theorem flatHalfBallPerturbationL_apply {α : ℝ≥0} {k : Fin 2} {R : ℝ}
    (hα : α ≤ 1) (hR : 0 < R)
    (a : Fin 2 → Fin 2 → Field α k R) (b : Fin 2 → Field α k R)
    (w : FlatHalfBallJets α k R) (x : flatHalfBallCore k R) :
    flatHalfBallPerturbationL hα hR a b w x =
      (∑ i, ∑ j, a i j x * w.val.2.2 x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i, b i x * w.val.2.1 x (EuclideanSpace.single i 1)) := by
  simp [flatHalfBallPerturbationL, principalTermL, driftTermL, flatHalfBallHessianL, evaluateFirstL, evaluateSecondL, v]

private theorem norm_holder_scalar_productL_le {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (f : HolderSpace α X ℝ) : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compHolder₂ f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro g
  have hm : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  exact (ContinuousLinearMap.norm_compHolder₂_apply_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) f g).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg f) hm) (norm_nonneg g))

private theorem norm_principalTermL_le {α : ℝ≥0} {k : Fin 2} {R : ℝ}
    (a : Field α k R) (i j : Fin 2) : ‖principalTermL a i j‖ ≤ ‖a‖ := by
  let C : HolderSpace α (flatHalfBallCore k R) H →L[ℝ] Field α k R :=
    HolderSpace.compLeftL (evaluateSecondL i j)
  have hC : ‖C‖ ≤ 1 :=
    (HolderSpace.norm_compLeftL_le _).trans (norm_evaluateSecondL_le i j)
  have hD : ‖C.comp flatHalfBallHessianL‖ ≤ 1 :=
    (C.opNorm_comp_le _).trans ((mul_le_mul hC norm_flatHalfBallHessianL_le
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  let M := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compHolder₂ a
  change ‖M.comp (C.comp flatHalfBallHessianL)‖ ≤ ‖a‖
  exact (M.opNorm_comp_le _).trans ((mul_le_mul (norm_holder_scalar_productL_le a) hD
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

private theorem norm_driftTermL_le {α : ℝ≥0} {k : Fin 2} {R : ℝ}
    (hα : α ≤ 1) (hR : 0 < R) (b : Field α k R) (i : Fin 2) :
    ‖driftTermL hα hR b i‖ ≤ 4 * ‖b‖ := by
  let C : HolderSpace α (flatHalfBallCore k R) D →L[ℝ] Field α k R :=
    HolderSpace.compLeftL (evaluateFirstL i)
  have hC : ‖C‖ ≤ 1 :=
    (HolderSpace.norm_compLeftL_le _).trans (norm_evaluateFirstL_le i)
  have hD : ‖C.comp (flatHalfBallFirstHolderL hα hR)‖ ≤ 4 :=
    (C.opNorm_comp_le _).trans ((mul_le_mul hC (norm_flatHalfBallFirstHolderL_le hα hR)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  let M := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compHolder₂ b
  change ‖M.comp (C.comp (flatHalfBallFirstHolderL hα hR))‖ ≤ 4 * ‖b‖
  exact (M.opNorm_comp_le _).trans ((mul_le_mul (norm_holder_scalar_productL_le b) hD
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem norm_flatHalfBallPerturbationL_le {α : ℝ≥0} {k : Fin 2} {R : ℝ}
    (hα : α ≤ 1) (hR : 0 < R)
    (a : Fin 2 → Fin 2 → Field α k R) (b : Fin 2 → Field α k R) :
    ‖flatHalfBallPerturbationL hα hR a b‖ ≤ (∑ i, ∑ j, ‖a i j‖) + 4 * ∑ i, ‖b i‖ := by
  have ha : ‖∑ i, ∑ j, principalTermL (a i j) i j‖ ≤ ∑ i, ∑ j, ‖a i j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_principalTermL_le (a i j) i j))
  have hb : ‖∑ i, driftTermL hα hR (b i) i‖ ≤ 4 * ∑ i, ‖b i‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_driftTermL_le hα hR (b i) i)
  unfold flatHalfBallPerturbationL
  exact (norm_add_le _ _).trans (add_le_add ha hb)

/-- A small variable principal perturbation and drift preserve surjectivity on the closed half-ball. -/
theorem exists_flatHalfBall_variable_elliptic_surjective {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (k : Fin 2) {R : ℝ} (hR : 0 < R)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hlo : ∀ x : E, lam * ‖x‖ ^ 2 ≤ A.toQuadraticForm' x)
    (hhi : ∀ x : E, A.toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) :
    ∃ ε > 0, ∀ (a : Fin 2 → Fin 2 → Field α k R) (b : Fin 2 → Field α k R),
      (∑ i, ∑ j, ‖a i j‖) + 4 * (∑ i, ‖b i‖) ≤ ε →
      Surjective (flatHalfBallPrincipalL α k R A + flatHalfBallPerturbationL hα1.le hR a b) := by
  obtain ⟨ε, hε, h⟩ := exists_surjective_perturbation_radius (flatHalfBallPrincipalL α k R A)
    (flatHalfBallPrincipalL_surjective hα hα1 k hR A hA hlam hLam hlo hhi)
  exact ⟨ε, hε, fun a b hab => h _ ((norm_flatHalfBallPerturbationL_le hα1.le hR a b).trans hab)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatHalfBall_variable_elliptic_surjective
