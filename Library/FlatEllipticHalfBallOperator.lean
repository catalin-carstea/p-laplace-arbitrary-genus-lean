import FlatEllipticHolderRightInverse
import BanachSurjectivePerturbation
import ClosedHolderJets
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import Proof.FoundationSupplement.TauCeti.Analysis.Holder.Bilinear

noncomputable section

set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 180000

open Function Filter Set Metric Matrix TauCeti
open scoped ContDiff NNReal Topology BigOperators BoundedContinuousFunction

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] D

local instance : NormedAddCommGroup H := ContinuousLinearMap.toNormedAddCommGroup

/-- The closed positive half-ball carries the Hölder forcing and the three jet readings. -/
def flatHalfBallCore (k : Fin 2) (R : ℝ) : Set E :=
  flatPositive (flatCoordinateL k) (closedBall 0 R)

/-- The open positive half-ball is the domain of the two derivative constraints. -/
def flatHalfBallOpen (k : Fin 2) (R : ℝ) : Set E :=
  ball 0 R ∩ {x | 0 < x k}

theorem flatHalfBallOpen_subset_core (k : Fin 2) (R : ℝ) :
    flatHalfBallOpen k R ⊆ flatHalfBallCore k R :=
  fun x hx => ⟨ball_subset_closedBall hx.1, by
    have h : 0 < x k := hx.2
    exact h.le⟩

theorem isOpen_flatHalfBallOpen (k : Fin 2) (R : ℝ) : IsOpen (flatHalfBallOpen k R) :=
  isOpen_ball.inter
    (isOpen_lt continuous_const (flatCoordinateL k).continuous)

theorem isCompact_flatHalfBallCore (k : Fin 2) (R : ℝ) : IsCompact (flatHalfBallCore k R) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (flatCoordinateL k).continuous)

/-- The closed jet graph with boundary values prescribed only on the flat face. -/
abbrev FlatHalfBallJets (α : ℝ≥0) (k : Fin 2) (R : ℝ) :=
  dirichletGraph (F := ℝ) α (flatHalfBallCore k R) (flatHalfBallOpen k R)
    {x : flatHalfBallCore k R | (x : E) k = 0}

instance flatHalfBallJets_complete (α : ℝ≥0) (k : Fin 2) (R : ℝ) :
    CompleteSpace (FlatHalfBallJets α k R) :=
  (isClosed_dirichletGraph α _ (isOpen_flatHalfBallOpen k R)
    (flatHalfBallOpen_subset_core k R) _).completeSpace_coe

/-- The coordinate contraction of a constant principal matrix with a Hessian. -/
def planarHessianContractionL (A : Matrix (Fin 2) (Fin 2) ℝ) : H →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j •
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ D (EuclideanSpace.single i 1)))

@[simp] theorem planarHessianContractionL_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (h : H) :
    planarHessianContractionL A h =
      ∑ i, ∑ j, A i j • h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [planarHessianContractionL]

/-- The continuous Hessian projection of the fixed half-ball jet graph. -/
def flatHalfBallHessianL {α : ℝ≥0} {k : Fin 2} {R : ℝ} :
    FlatHalfBallJets α k R →L[ℝ] HolderSpace α (flatHalfBallCore k R) H :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (Submodule.subtypeL _))

/-- The constant principal operator on the fixed closed jet graph and Hölder target. -/
def flatHalfBallPrincipalL (α : ℝ≥0) (k : Fin 2) (R : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    FlatHalfBallJets α k R →L[ℝ] HolderSpace α (flatHalfBallCore k R) ℝ :=
  (HolderSpace.compLeftL (planarHessianContractionL A)).comp flatHalfBallHessianL

@[simp] theorem flatHalfBallPrincipalL_apply {α : ℝ≥0} {k : Fin 2} {R : ℝ}
    (A : Matrix (Fin 2) (Fin 2) ℝ) (u : FlatHalfBallJets α k R) (x : flatHalfBallCore k R) :
    flatHalfBallPrincipalL α k R A u x = planarHessianContractionL A (u.val.2.2 x) := by
  simp [flatHalfBallPrincipalL, flatHalfBallHessianL]

private theorem exists_flatHalfBall_forcing_extension (k : Fin 2) {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ≥0} (f : HolderSpace α (flatHalfBallCore k R) ℝ) :
    ∃ (F : E → ℝ) (K : ℝ≥0),
      HolderOnWith K α F {x : E | 0 ≤ x k} ∧ (∀ x, ‖F x‖ ≤ ‖f‖) ∧
      ∀ x : flatHalfBallCore k R, F x = f x := by
  have hret (x : E) (hx : 0 ≤ x k) : radialRetraction R x ∈ flatHalfBallCore k R := by
    refine ⟨radialRetraction_mem_closedBall hR x, ?_⟩
    change 0 ≤ radialRetraction R x k
    rw [radialRetraction_def, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (le_min zero_le_one (div_nonneg hR (norm_nonneg _))) hx
  let F (x : E) := if hx : 0 ≤ x k then f ⟨radialRetraction R x, hret x hx⟩ else 0
  refine ⟨F, ‖f‖₊ * 2 ^ (α : ℝ), ?_, ?_, ?_⟩
  · apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hx' : 0 ≤ x k := hx
    have hy' : 0 ≤ y k := hy
    simp only [F, dite_eq_left hx', dite_eq_left hy']
    have hh := (f.holderWith_nnnorm.holderOnWith univ).dist_le
      (mem_univ (⟨radialRetraction R x, hret x hx'⟩ : flatHalfBallCore k R))
      (mem_univ ⟨radialRetraction R y, hret y hy'⟩)
    calc
      _ ≤ ‖f‖ * dist (radialRetraction R x) (radialRetraction R y) ^ (α : ℝ) := hh
      _ ≤ ‖f‖ * (2 * dist x y) ^ (α : ℝ) := by
        gcongr
        exact (lipschitzWith_radialRetraction hR).dist_le_mul x y
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) dist_nonneg]
        simp [mul_assoc]
  · intro x
    by_cases hx : 0 ≤ x k
    · simp only [F, dite_eq_left hx]
      exact f.norm_apply_le _
    · simp [F, hx]
  · intro x
    have hx : 0 ≤ (x : E) k := x.2.2
    simp only [F, dite_eq_left hx]
    congr 1
    apply Subtype.ext
    exact radialRetraction_of_norm_le (mem_closedBall_zero_iff.mp x.2.1)

private theorem exists_flatHalfBallJet_of_solution
    {α : ℝ≥0} {k : Fin 2} {R T : ℝ} (hRT : R < T) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 T))
    {J : ℝ≥0} (hHu : HolderOnWith J α (fderiv ℝ (fderiv ℝ u)) (ball 0 T))
    (hz : ∀ x ∈ flatHalfBallCore k R, x k = 0 → u x = 0) :
    ∃ w : FlatHalfBallJets α k R, ∀ x : flatHalfBallCore k R,
      w.val.2.2 x = fderiv ℝ (fderiv ℝ u) (x : E) := by
  let S := flatHalfBallCore k R
  let U := flatHalfBallOpen k R
  let W := ball (0 : E) T
  have hSW : S ⊆ W := fun _ hx => closedBall_subset_ball hRT hx.1
  have hUS : U ⊆ S := flatHalfBallOpen_subset_core k R
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_flatHalfBallCore k R)
  let du := fderiv ℝ u
  let hh := fderiv ℝ du
  have hu' : ContDiffOn ℝ (1 + 1) u W := hu
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mp hu'
  have hdC : ContDiffOn ℝ 1 du W := h2.2.2
  have hdC' : ContDiffOn ℝ (0 + 1) du W := hdC
  have hhdC : ContinuousOn hh W :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mp hdC').2.2.continuousOn
  let uC : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => u x, continuousOn_iff_continuous_domRestrict.mp (hu.continuousOn.mono hSW)⟩
  let dC : S →ᵇ D := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => du x, continuousOn_iff_continuous_domRestrict.mp (hdC.continuousOn.mono hSW)⟩
  let hC : S →ᵇ H := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => hh x, continuousOn_iff_continuous_domRestrict.mp (hhdC.mono hSW)⟩
  have hhC : HolderWith J α (hC : S → H) := by
    rw [← holderOnWith_univ]
    exact HolderOnWith.of_dist_le fun x _ y _ => hHu.dist_le (hSW x.2) (hSW y.2)
  let hhH : HolderSpace α S H := .ofBoundedContinuousFunction hC hhC.memHolder
  refine ⟨⟨(uC, dC, hhH), ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    have eU : domainRead S uC =ᶠ[𝓝 x] u :=
      ((isOpen_flatHalfBallOpen k R).eventually_mem hx).mono fun y hy =>
        domainRead_of_mem _ _ (hUS hy)
    rw [domainRead_of_mem _ _ (hUS hx)]
    exact ((hu.contDiffAt (isOpen_ball.mem_nhds (hSW (hUS hx)))).differentiableAt
      (by norm_num)).hasFDerivAt.congr_of_eventuallyEq eU
  · intro x hx
    have eD : domainRead S dC =ᶠ[𝓝 x] du :=
      ((isOpen_flatHalfBallOpen k R).eventually_mem hx).mono fun y hy =>
        domainRead_of_mem _ _ (hUS hy)
    rw [domainRead_of_mem _ _ (hUS hx)]
    exact ((hdC.contDiffAt (isOpen_ball.mem_nhds (hSW (hUS hx)))).differentiableAt
      (by norm_num)).hasFDerivAt.congr_of_eventuallyEq eD
  · intro x hx
    exact hz x x.2 hx

/-- The fixed half-ball principal operator is onto its full Hölder target. This includes
forcing on the curved edge of the core and imposes no boundary value there. -/
theorem flatHalfBallPrincipalL_surjective {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (k : Fin 2) {R : ℝ} (hR : 0 < R)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hlo : ∀ x : E, lam * ‖x‖ ^ 2 ≤ A.toQuadraticForm' x)
    (hhi : ∀ x : E, A.toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) :
    Surjective (flatHalfBallPrincipalL α k R A) := by
  intro f
  obtain ⟨F, K, hFK, hFM, hFe⟩ := exists_flatHalfBall_forcing_extension k hR.le f
  let r := (R + 1) / √lam
  have hr : 0 < r := div_pos (by linarith) (Real.sqrt_pos.2 hlam)
  have hRT : R < √lam * r := by
    rw [show √lam * r = R + 1 by dsimp [r]; field_simp]
    linarith
  obtain ⟨u, hu, ⟨J, hHu⟩, hEq, hz⟩ := exists_flatDirichlet_elliptic_holder_solution k A hA
    hlam hLam hlo hhi (M := ‖f‖₊) hα hα1 hr
    (hFK.mono (fun _ hx => hx.2))
    (fun x _ => hFM x)
  obtain ⟨w, hw⟩ := exists_flatHalfBallJet_of_solution hRT hu hHu
    (fun x hx hx₀ => hz ⟨hx₀, closedBall_subset_closedBall hRT.le hx.1⟩)
  refine ⟨w, HolderSpace.ext fun x => ?_⟩
  rw [flatHalfBallPrincipalL_apply, hw, planarHessianContractionL_apply]
  calc
    _ = F (x : E) := hEq ⟨closedBall_subset_ball hRT x.2.1, x.2.2⟩
    _ = f x := hFe x

end PLaplaceGenus

#print axioms PLaplaceGenus.flatHalfBallPrincipalL_surjective
