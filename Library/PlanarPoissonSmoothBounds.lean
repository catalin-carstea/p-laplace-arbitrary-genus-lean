import FlatPlanarPoissonPotential
import Proof.FoundationSupplement.TauCeti.Analysis.Calculus.BumpFunction.HolderApproximation
import TauCeti.Analysis.Holder.Interpolation

noncomputable section

open Function Filter Set Metric MeasureTheory InnerProductSpace Laplacian TauCeti TauCeti.PDE
open scoped ContDiff NNReal Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => Complex.orthonormalBasisOneI.repr.symm

/-- Smooth approximation with uniform seminorm, size, and support control, in real coordinates. -/
theorem exists_flatPoisson_forcing_approximation
    {f : E → ℝ} {α K M : ℝ≥0} (hα : 0 < α) (hf : HolderWith K α f)
    (hM : ∀ x, ‖f x‖ ≤ M) {s : ℝ} (hs : support f ⊆ closedBall 0 s) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, support (g n) ⊆ closedBall 0 (s + 1)) ∧
      (∀ n, HolderWith K α (g n)) ∧ (∀ n x, ‖g n x‖ ≤ M) ∧
      TendstoUniformly g f atTop := by
  have hf' : HolderWith K α (f ∘ (e).symm) := by
    intro x y
    simpa only [Function.comp_apply, (e).symm.isometry.edist_eq] using hf ((e).symm x) ((e).symm y)
  have hs' : support (f ∘ (e).symm) ⊆ closedBall (0 : ℂ) s := by
    intro x hx
    have hh := hs (show (e).symm x ∈ support f from hx)
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hh
  obtain ⟨g, hgc, hgs, hgK, hgM, hgf⟩ :=
    exists_contDiff_support_subset_holderWith_tendstoUniformly hα hf'
      (fun x => hM ((e).symm x)) hs'
  refine ⟨fun n => g n ∘ e, fun n => (hgc n).comp (e).toContinuousLinearMap.contDiff,
    ?_, (fun n x y => by simpa only [Function.comp_apply, (e).isometry.edist_eq] using hgK n (e x) (e y)), fun n x => hgM n (e x), ?_⟩
  · intro n x hx
    have hh := hgs n (show e x ∈ support (g n) from hx)
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hh
  · rw [Metric.tendstoUniformly_iff] at hgf ⊢
    intro ε hε
    filter_upwards [hgf ε hε] with n hn x
    simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hn (e x)

private theorem exists_holderOnWith_second_of_smooth
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (r : ℝ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall 0 r) := by
  have hH : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 u) := hu.iteratedFDeriv_right (by norm_num)
  obtain ⟨K, hK⟩ := hH.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) r) (isCompact_closedBall (0 : E) r)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    hH.continuous.continuousOn
  exact ⟨K + 2 * M.toNNReal, hK.holderOnWith_of_norm_le
    (fun x hx => (hM x hx).trans (Real.le_coe_toNNReal M)) hα⟩

/-- Pointwise and Hölder estimates on smooth planar Poisson solutions on a fixed smaller ball. -/
theorem exists_smooth_planarPoisson_jet_bounds {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 < t) (Mu K : ℝ≥0) :
    ∃ H : ℝ≥0, ∃ Md Mh : ℝ,
      ∀ {u : E → ℝ}, ContDiff ℝ ∞ u →
      (∀ x ∈ ball (0 : E) (4 * t), ‖u x‖ ≤ Mu) →
      HolderOnWith K α (Δ u) (ball (0 : E) (4 * t)) →
      HolderOnWith H α (fderiv ℝ (fderiv ℝ u)) (closedBall (0 : E) t) ∧
      (∀ x ∈ closedBall (0 : E) t, ‖fderiv ℝ u x‖ ≤ Md) ∧
      (∀ x ∈ closedBall (0 : E) t, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Mh) := by
  obtain ⟨C, _hC, hest⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := 1) hα hα1 1 1 0
  let H := (C * ((2 * t) ^ (-(2 + (α : ℝ))) * (Mu : ℝ) + K)).toNNReal
  let δ := t / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨H, Mu / δ + H * δ ^ (1 + (α : ℝ)),
    2 * Mu / δ ^ 2 + 3 * H * δ ^ (α : ℝ), ?_⟩
  intro u hu hM hf
  let U := ball (0 : E) (4 * t)
  have hU : ball (0 : E) (2 * (2 * t)) = U := by change ball (0 : E) (2 * (2 * t)) = ball 0 (4 * t); congr 1; ring
  have hsub : closedBall (0 : E) (2 * t) ⊆ U := closedBall_subset_ball (by linarith)
  have hL {x : E} : (∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j •
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = Δ u x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [Matrix.one_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  have hf' : HolderOnWith K α (fun x => ∑ i : Fin 2, ∑ j : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball 0 (2 * (2 * t))) := by
    rw [hU]
    simpa only [hL] using hf
  have h₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closedBall 0 (2 * t)) :=
    hest (Ka := 0) (Mu := Mu) (by positivity : 0 < 2 * t) (uniformlyEllipticOn_const_one_one _)
      (fun _ _ => HolderOnWith.of_dist_le fun _ _ _ _ => by simp) (by simp)
      h₂.contDiffOn (fun x hx => by rw [hU] at hx; simpa only [Real.norm_eq_abs] using hM x hx)
      (fun ρ _ => exists_holderOnWith_second_of_smooth hu ρ hα1.le) hf'
  have hδsub x (hx : x ∈ closedBall (0 : E) t) : closedBall x (2 * δ) ⊆ closedBall 0 (2 * t) := by
    intro y hy
    simp only [mem_closedBall] at hx hy ⊢
    have hh := dist_triangle y x 0
    dsimp [δ] at hy
    linarith
  refine ⟨((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2 hH).mono
    (closedBall_subset_closedBall (by linarith)), ?_, ?_⟩
  · intro x hx
    exact hH.norm_fderiv_le_of_contDiffOn isOpen_ball h₂.contDiffOn hsub
      (fun y hy => hM y (hsub hy)) hδ
      ((closedBall_subset_closedBall (by linarith : δ ≤ 2 * δ)).trans (hδsub x hx))
  · intro x hx
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hH.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball h₂.contDiffOn hsub
      (fun y hy => hM y (hsub hy)) hδ (hδsub x hx)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatPoisson_forcing_approximation
#print axioms PLaplaceGenus.exists_smooth_planarPoisson_jet_bounds
