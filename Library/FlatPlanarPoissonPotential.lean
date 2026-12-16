import ReflectedHalfBallSchauder
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.FundamentalSolution.Planar.Holder
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain

noncomputable section

open Function Set Metric MeasureTheory InnerProductSpace Laplacian TauCeti
open scoped ContDiff Convolution

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => Complex.orthonormalBasisOneI.repr.symm

/-- Planar potential with positive Poisson sign, in real orthonormal coordinates. -/
def flatPoissonPotential (f : E → ℝ) (x : E) : ℝ :=
  -(planarNewtonianKernel ⋆ (f ∘ (e).symm)) (e x)

theorem contDiff_flatPoissonPotential {n : ℕ∞} {f : E → ℝ}
    (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ContDiff ℝ n (flatPoissonPotential f) := by
  exact (contDiff_planarNewtonianKernel_convolution
    (hf.comp (e).symm.toContinuousLinearMap.contDiff)
    (hc.comp_homeomorph (e).symm.toHomeomorph)).neg.comp
    (e).toContinuousLinearMap.contDiff

theorem laplacian_flatPoissonPotential {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Δ (flatPoissonPotential f) = f := by
  funext x
  change Δ ((-(planarNewtonianKernel ⋆ (f ∘ (e).symm))) ∘ e) x = f x
  have hp : ContDiff ℝ 2 (f ∘ (e).symm) :=
    hf.comp (e).symm.toContinuousLinearMap.contDiff
  have hpc : HasCompactSupport (f ∘ (e).symm) := hc.comp_homeomorph (e).symm.toHomeomorph
  rw [laplacian_comp_linearIsometryEquiv_right, Function.comp_apply, laplacian_neg,
    laplacian_planarNewtonianKernel_convolution hp hpc]
  simp only [Pi.neg_apply, neg_neg, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

/-- A local norm bound for the potential, with a constant depending only on two radii. -/
theorem exists_flatPoissonPotential_bound (r R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℝ) (M : ℝ),
      support f ⊆ closedBall 0 r →
      (∀ x, ‖f x‖ ≤ M) →
      ∀ x ∈ closedBall (0 : E) R, ‖flatPoissonPotential f x‖ ≤ C * M := by
  refine ⟨∫ z, ‖(closedBall (0 : ℂ) (r + R)).indicator planarNewtonianKernel z‖,
    integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro f M hs hM x hx
  have hs' : support (f ∘ (e).symm) ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    have hz' := hs (show (e).symm z ∈ support f from hz)
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hz'
  have hx' : e x ∈ closedBall (0 : ℂ) R := by
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  rw [flatPoissonPotential, norm_neg]
  exact norm_planarNewtonianKernel_convolution_le hs' (fun z => hM ((e).symm z)) hx'

/-- Odd projection of the planar potential across the coordinate face. -/
def flatDirichletPotential (k : Fin 2) (f : E → ℝ) : E → ℝ :=
  (2⁻¹ : ℝ) • (flatPoissonPotential f - flatPoissonPotential f ∘ flatReflection k)

theorem flatDirichletPotential_reflect (k : Fin 2) (f : E → ℝ) (x : E) :
    flatDirichletPotential k f (flatReflection k x) = -flatDirichletPotential k f x := by
  simp only [flatDirichletPotential, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
    flatReflection_self_self, smul_eq_mul]
  ring

theorem flatDirichletPotential_face (k : Fin 2) (f : E → ℝ) {x : E} (hx : x k = 0) :
    flatDirichletPotential k f x = 0 := by
  simp [flatDirichletPotential, flatReflection_apply_of_zero k hx]

theorem contDiff_flatDirichletPotential (k : Fin 2) {n : ℕ∞} {f : E → ℝ}
    (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ContDiff ℝ n (flatDirichletPotential k f) := by
  have hp := contDiff_flatPoissonPotential hf hc
  exact (hp.sub (hp.comp (flatReflection k).toContinuousLinearMap.contDiff)).const_smul (2⁻¹ : ℝ)

/-- The planar Dirichlet right inverse for smooth compactly supported odd forcing. -/
theorem laplacian_flatDirichletPotential (k : Fin 2) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (ho : ∀ x, f (flatReflection k x) = -f x) :
    Δ (flatDirichletPotential k f) = f := by
  let v := flatPoissonPotential f
  let R := flatReflection k
  have hv : ContDiff ℝ 2 v := contDiff_flatPoissonPotential hf hc
  have hvr : ContDiff ℝ 2 (v ∘ R) := hv.comp R.toContinuousLinearMap.contDiff
  have hΔ : Δ v = f := laplacian_flatPoissonPotential hf hc
  funext x
  have hvx : ContDiffAt ℝ 2 (v - v ∘ R) x := (hv.sub hvr).contDiffAt
  change Δ ((2⁻¹ : ℝ) • (v - v ∘ R)) x = f x
  rw [laplacian_smul (2⁻¹ : ℝ) hvx, hv.contDiffAt.laplacian_sub hvr.contDiffAt,
    laplacian_comp_linearIsometryEquiv_right, Function.comp_apply, hΔ, ho, smul_eq_mul]
  ring

theorem exists_flatDirichletPotential_bound (k : Fin 2) (r R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℝ) (M : ℝ),
      support f ⊆ closedBall 0 r →
      (∀ x, ‖f x‖ ≤ M) →
      ∀ x ∈ closedBall (0 : E) R, ‖flatDirichletPotential k f x‖ ≤ C * M := by
  obtain ⟨C, hC, hp⟩ := exists_flatPoissonPotential_bound r R
  refine ⟨C, hC, ?_⟩
  intro f M hs hM x hx
  have hx' : flatReflection k x ∈ closedBall (0 : E) R := by
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  simp only [flatDirichletPotential, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
    norm_smul, Real.norm_eq_abs (2⁻¹ : ℝ), abs_of_nonneg (by norm_num : 0 ≤ (2⁻¹ : ℝ))]
  calc
    _ ≤ 2⁻¹ * (‖flatPoissonPotential f x‖ + ‖flatPoissonPotential f (flatReflection k x)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ C * M := by linarith [hp f M hs hM x hx, hp f M hs hM _ hx']

/-- The planar potential gains one classical derivative for continuous compactly supported data. -/
theorem contDiff_one_flatPoissonPotential {f : E → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ContDiff ℝ 1 (flatPoissonPotential f) := by
  have hp : ContDiff ℝ (0 : ℕ∞) (f ∘ (e).symm) :=
    contDiff_zero.mpr (hf.comp (e).symm.continuous)
  have hpc : HasCompactSupport (f ∘ (e).symm) := hc.comp_homeomorph (e).symm.toHomeomorph
  have hg := contDiff_succ_planarNewtonianKernel_convolution hp hpc
  have hg' : ContDiff ℝ 1 (planarNewtonianKernel ⋆ (f ∘ (e).symm)) := by simpa using hg
  exact hg'.neg.comp (e).toContinuousLinearMap.contDiff

end PLaplaceGenus

#print axioms PLaplaceGenus.laplacian_flatDirichletPotential
#print axioms PLaplaceGenus.exists_flatDirichletPotential_bound
