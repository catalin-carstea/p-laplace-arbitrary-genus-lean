import ReconstructionSchauderG2Core4

/-!
# Reconstruction, premise G2: elementary facts for the localisation

* `rb_RBHolderC_of_contDiffOn`: smooth functions on a compact convex set are `C^{k,γ}`;
* `rb_RBHolderC_two_of_gradient`: `u ∈ C^{2,γ}` when `∇u = v ∈ C^{1,γ}`;
* `rb_exists_ellipticity`: uniform ellipticity constants of a continuous positive definite
  matrix field on a compact set;
* `rbSym`, `rb_contract_rbSym`: symmetrising the coefficients does not change the contraction with
  a symmetric jet.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Smooth functions on a compact convex set are `C^{k,γ}`. -/
theorem rb_RBHolderC_of_contDiffOn {γ : ℝ≥0} {S : Set E} (hSu : UniqueDiffOn ℝ S)
    (hSc : Convex ℝ S) (hSk : IsCompact S) {D : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (hγ1 : γ ≤ 1) (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiffOn ℝ ∞ g S) : RBHolderC γ S k F g := by
  induction k generalizing F g with
  | zero =>
    obtain ⟨M, hM⟩ := hSk.exists_bound_of_continuousOn hg.continuousOn
    obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith (by simp) hSc hSk
    exact ⟨⟨M, hM⟩, _, RBHolderC.holderOnWith_of_lipschitz hD hγ1
      fun x hx y hy => hL.dist_le_mul x hx y hy⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := hSk.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨⟨M, hM⟩, fun x hx => hg.differentiableOn (by simp) x hx,
      ih (hg.fderivWithin hSu (by simp))⟩

/-- `u ∈ C^{2,γ}` on the closed patch when its gradient `v` is `C^{1,γ}` there. -/
theorem rb_RBHolderC_two_of_gradient {γ : ℝ≥0} (hγ : 0 < γ) {q₀ : E} {r : ℝ} (hq₀ : 0 ≤ q₀ 0)
    (hr : 0 < r) {u : E → ℝ} {v : E → Covector} (hu : ContinuousOn u (rrClosedPatch q₀ r))
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v) :
    RBHolderC γ (rrClosedPatch q₀ r) 2 ℝ u := by
  have hSu := rb_uniqueDiffOn_rrClosedPatch hq₀ hr
  have hvc : ContinuousOn v (rrClosedPatch q₀ r) := (hv.contDiffOn hSu hγ).continuousOn
  have hder := rb_hasFDerivWithinAt_of_chartDifferential hq₀ hr hu hdu hvc
  obtain ⟨M, hM⟩ := (rb_isCompact_rrClosedPatch q₀ r).exists_bound_of_continuousOn hu
  exact ⟨⟨M, hM⟩, fun x hx => (hder x hx).differentiableWithinAt,
    (hv.clm hSu rbLin).congr fun x hx => ((hder x hx).fderivWithin (hSu x hx)).symm⟩

theorem rb_quadratic_smul (A : Mat₂) (c : ℝ) (y : E) :
    A.toQuadraticForm' (c • y) = c ^ 2 * A.toQuadraticForm' y := by
  have := QuadraticMap.map_smul A.toQuadraticForm' c y.ofLp
  simpa [sq, smul_eq_mul] using this

theorem rb_quadratic_continuous {S : Set E} {A : E → Mat₂} (hA : ContinuousOn A S) :
    ContinuousOn (fun z : E × E => (A z.1).toQuadraticForm' z.2) (S ×ˢ univ) := by
  have hA' : ContinuousOn (fun z : E × E => A z.1) (S ×ˢ univ) :=
    hA.comp continuous_fst.continuousOn fun z hz => hz.1
  have hAij : ∀ i j : Fin 2, ContinuousOn (fun z : E × E => A z.1 i j) (S ×ˢ univ) := by
    intro i j
    have hc : Continuous (fun M : Mat₂ => M i j) := (continuous_apply j).comp (continuous_apply i)
    exact hc.comp_continuousOn hA'
  have hy : ∀ i : Fin 2, ContinuousOn (fun z : E × E => z.2 i) (S ×ˢ univ) := fun i =>
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
  have heq : ∀ z : E × E, (A z.1).toQuadraticForm' z.2 =
      z.2 0 * (A z.1 0 0 * z.2 0 + A z.1 0 1 * z.2 1) +
        z.2 1 * (A z.1 1 0 * z.2 0 + A z.1 1 1 * z.2 1) := by
    intro z
    rw [Matrix.toQuadraticForm'_apply]
    simp only [dotProduct, mulVec, Fin.sum_univ_two]
  have hR : ContinuousOn (fun z : E × E => z.2 0 * (A z.1 0 0 * z.2 0 + A z.1 0 1 * z.2 1) +
        z.2 1 * (A z.1 1 0 * z.2 0 + A z.1 1 1 * z.2 1)) (S ×ˢ univ) :=
    ContinuousOn.add (ContinuousOn.mul (hy 0) (ContinuousOn.add (ContinuousOn.mul (hAij 0 0) (hy 0))
      (ContinuousOn.mul (hAij 0 1) (hy 1)))) (ContinuousOn.mul (hy 1)
      (ContinuousOn.add (ContinuousOn.mul (hAij 1 0) (hy 0)) (ContinuousOn.mul (hAij 1 1) (hy 1))))
  exact hR.congr fun z _ => heq z

/-- **Uniform ellipticity constants** of a continuous positive definite matrix field on a
compact set. -/
theorem rb_exists_ellipticity {S : Set E} (hSk : IsCompact S) (hSne : S.Nonempty)
    {A : E → Mat₂} (hA : ContinuousOn A S)
    (hpos : ∀ x ∈ S, ∀ η : Covector, η ≠ 0 → 0 < η ⬝ᵥ A x *ᵥ η) :
    ∃ lam Lam : ℝ, 0 < lam ∧ 0 < Lam ∧ ∀ x ∈ S, ∀ y : E,
      lam * ‖y‖ ^ 2 ≤ (A x).toQuadraticForm' y ∧ (A x).toQuadraticForm' y ≤ Lam * ‖y‖ ^ 2 := by
  obtain ⟨T, hTdef⟩ : ∃ T : Set (E × E), T = S ×ˢ sphere (0 : E) 1 := ⟨_, rfl⟩
  have hTk : IsCompact T := hTdef ▸ hSk.prod (isCompact_sphere 0 1)
  have hsne : (sphere (0 : E) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
  have hTne : T.Nonempty := hTdef ▸ hSne.prod hsne
  have hφ : ContinuousOn (fun z : E × E => (A z.1).toQuadraticForm' z.2) T :=
    (rb_quadratic_continuous hA).mono (hTdef ▸ prod_mono subset_rfl (subset_univ _))
  obtain ⟨z₁, hz₁, hmin⟩ := hTk.exists_isMinOn hTne hφ
  obtain ⟨z₂, hz₂, hmax⟩ := hTk.exists_isMaxOn hTne hφ
  have hposT : ∀ z ∈ T, 0 < (A z.1).toQuadraticForm' z.2 := by
    intro z hz
    rw [hTdef] at hz
    rw [Matrix.toQuadraticForm'_apply]
    refine hpos z.1 hz.1 _ fun h0 => ?_
    have h1 : ‖z.2‖ = 1 := by simpa using hz.2
    have : z.2 = 0 := by
      ext i
      have := congrFun h0 i
      simpa using this
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨_, _, hposT z₁ hz₁, (hposT z₂ hz₂), fun x hx y => ?_⟩
  by_cases hy : y = 0
  · subst hy
    rw [norm_zero, WithLp.ofLp_zero, QuadraticMap.map_zero]
    constructor <;> norm_num
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨y', hy'def⟩ : ∃ y' : E, y' = ‖y‖⁻¹ • y := ⟨_, rfl⟩
  have hy' : (x, y') ∈ T := by
    rw [hTdef]
    refine ⟨hx, ?_⟩
    rw [mem_sphere_zero_iff_norm, hy'def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne']
  have hyy : y = ‖y‖ • y' := by rw [hy'def, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  have hq : (A x).toQuadraticForm' y = ‖y‖ ^ 2 * (A x).toQuadraticForm' y' := by
    have := rb_quadratic_smul (A x) ‖y‖ y'
    have h' : y.ofLp = ‖y‖ • y'.ofLp := by rw [← WithLp.ofLp_smul, ← hyy]
    rw [h']
    exact this
  have h1 := isMinOn_iff.1 hmin _ hy'
  have h2 := isMaxOn_iff.1 hmax _ hy'
  have hn2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  rw [hq]
  constructor
  · nlinarith
  · nlinarith

/-- The symmetric part of a matrix. -/
def rbSym (A : Mat₂) : Mat₂ := fun i j => (A i j + A j i) / 2

theorem rbSym_isHermitian (A : Mat₂) : (rbSym A).IsHermitian := by
  ext i j
  simp [rbSym, add_comm]

theorem rbSym_quadratic (A : Mat₂) (η : Covector) :
    η ⬝ᵥ rbSym A *ᵥ η = η ⬝ᵥ A *ᵥ η := by
  simp only [dotProduct, mulVec, rbSym, Fin.sum_univ_two]
  ring

theorem rb_contract_rbSym (A : Mat₂) (M : E →L[ℝ] E →L[ℝ] ℝ)
    (hM : M (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      M (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)) :
    contractEllipticJet (rbSym A) M = contractEllipticJet A M := by
  simp only [contractEllipticJet, rbSym, Fin.sum_univ_two]
  rw [hM]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_RBHolderC_of_contDiffOn
#print axioms PLaplaceGenus.rb_RBHolderC_two_of_gradient
#print axioms PLaplaceGenus.rb_exists_ellipticity
#print axioms PLaplaceGenus.rb_contract_rbSym
