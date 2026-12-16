import SurfaceLinearizedSchauderCoefficients
import SurfaceDirichletBoundaryPatch
import SurfaceHolderRange

noncomputable section

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 175000

open Filter Function Set Matrix TauCeti TauCeti.PDE Metric
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)

local notation "J" => SurfaceJets α c
local notation "D₀" => SurfaceDirichletJets α c
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

include coeff in
/-- The actual linearized Dirichlet operator obeys a boundary patch estimate
with a compact continuous-jet remainder and a multiplier tending to zero
on the original Hölder jet norm as the patch radius decreases. -/
theorem exists_surfaceLinearized_boundaryPatch_estimate
    (hα : 0 < α) (hα1 : α < 1) {p : ℝ} (hp : 1 < p)
    (hσ : ∀ x, 0 < σ x) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (w̃ w) hnc) i x)
    (i : ι) :
    ∃ (lam Lam : ℝ) (A ε : ℝ → ℝ),
      0 < lam ∧ 0 < Lam ∧
      (∀ r > 0, 0 ≤ A r ∧ 0 ≤ ε r) ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
      ∀ (w : D₀) (x₀ : E), x₀ 0 = 0 → ∀ r > 0,
        flatPositive (flatCoordinateL 0) (ball x₀ (√Lam * (4 * r))) ⊆ (c i).coordinateClosure →
        HolderOnWith
          (A r * (‖L w‖ + ‖surfaceDirichletContinuousReadingsL c w‖) + ε r * ‖w‖).toNNReal α
          (surfaceJetSecond c (w̃ w) i) (flatPositive (flatCoordinateL 0) (closedBall x₀ (√lam * r))) := by
  obtain ⟨a, b, lam, Lam, Ka, KB, MB, hEll, hHerm, hKa, hKB, hMB, hEq⟩ :=
    exists_surfaceJetLinearized_schauderCoefficients c hc horient coeff hα1.le hp hσ z₀ hnc i
  obtain ⟨C, hC, hest⟩ := exists_surfaceDirichletJet_boundaryPatch_Schauder c hc hα hα1
  have hLam : 0 < Lam := hEll.pos.trans_le hEll.le
  let D := (√lam)⁻¹ ^ 2 * C * (√lam)⁻¹ ^ (α : ℝ)
  let W := (√Lam) ^ (α : ℝ)
  let R (r : ℝ) := √Lam * (4 * r)
  let δ (r : ℝ) := (Ka : ℝ) * R r ^ (α : ℝ)
  let A (r : ℝ) := D * (r ^ (-(2 + (α : ℝ))) * (1 + (1 + MB + 4 * δ r) * (2 * r) ^ 2) +
    (1 + ((2 * R r) ^ (1 - (α : ℝ)) * MB + KB) + 4 * Ka) * W)
  let ε (r : ℝ) := D * (4 * δ r * W)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨lam, Lam, A, ε, hEll.pos, hLam, ?_, ?_, ?_⟩
  · intro r hr
    dsimp [A, ε, δ, R]
    constructor <;> positivity
  · have hcR : Continuous R := continuous_const.mul (continuous_const.mul continuous_id)
    have hδ : Continuous δ := continuous_const.mul
      ((Real.continuous_rpow_const α.coe_nonneg).comp hcR)
    have hε : Continuous ε := continuous_const.mul ((continuous_const.mul hδ).mul continuous_const)
    have hε₀ : ε 0 = 0 := by
      simp [ε, δ, R, Real.zero_rpow (show (α : ℝ) ≠ 0 by exact_mod_cast hα.ne')]
    have ht : Tendsto ε (𝓝 (0 : ℝ)) (𝓝 (ε 0)) := hε.continuousAt
    simpa only [hε₀] using ht
  · intro w x₀ hx₀ r hr hP
    let T := ‖L w‖ + ‖surfaceDirichletContinuousReadingsL c w‖
    let f := (L w).val i
    let P := flatPositive (flatCoordinateL 0) (ball x₀ (R r))
    have hcenter : x₀ ∈ P := ⟨mem_ball_self (by dsimp [R]; positivity), hx₀.ge⟩
    have hxc := hP hcenter
    have hF (x : E) (hx : x ∈ P ∩ ↑(c i).domain) :
        contractEllipticJet (a x) (surfaceJetSecond c (w̃ w) i x) +
          surfaceJetFirst c (w̃ w) i x (b x) = domainRead (c i).coordinateClosure f.toBoundedContinuousFunction x := by
      have h := (hL w i ⟨x, hP hx.1⟩ hx.2).trans (hEq (w̃ w) x hx.2)
      rw [domainRead_of_mem _ _ (hP hx.1)]
      exact h.symm
    have hpst := hest w i hEll.pos hLam hr x₀ hx₀ f hP (hHerm _ hxc)
      (hEll.lower_bound hxc) (fun x => by
        rw [← matrixBilinearForm_self, matrixBilinearForm_apply, pow_two, ← mul_assoc]
        exact (le_abs_self _).trans (hEll.upper_bound hxc x x))
      (fun k l => (hKa k l).mono hP) (hKB.mono hP) (fun x hx => hMB x (hP hx)) hF
    apply hpst.mono_const
    apply Real.toNNReal_mono
    push_cast
    have hRpos : 0 < R r := by dsimp [R]; positivity
    have hRchart : ‖surfaceDirichletContinuousReadingsL c w i‖ ≤
        ‖surfaceDirichletContinuousReadingsL c w‖ :=
      norm_le_pi_norm (surfaceDirichletContinuousReadingsL c w) i
    have hcompact : ‖surfaceDirichletContinuousReadingsL c w‖ ≤ T := le_add_of_nonneg_left (norm_nonneg _)
    have hTf : ‖L w‖ ≤ T := le_add_of_nonneg_right (norm_nonneg _)
    have hU : ‖(w.val i).val.1‖ ≤ T :=
      (norm_fst_le (surfaceDirichletContinuousReadingsL c w i)).trans (hRchart.trans hcompact)
    have hG : ‖(w.val i).val.2.1‖ ≤ T :=
      (norm_fst_le (surfaceDirichletContinuousReadingsL c w i).2).trans
        ((norm_snd_le _).trans (hRchart.trans hcompact))
    have hH : ‖(w.val i).val.2.2.toBoundedContinuousFunction‖ ≤ T :=
      (norm_snd_le (surfaceDirichletContinuousReadingsL c w i).2).trans
        ((norm_snd_le _).trans (hRchart.trans hcompact))
    have hKH : ‖(w.val i).val.2.2‖ ≤ ‖w‖ := by
      exact (norm_snd_le _).trans ((norm_snd_le _).trans (norm_le_pi_norm w.val i))
    have hKF : ‖f‖ ≤ T := (norm_le_pi_norm (L w).val i).trans hTf
    have hMF := f.norm_toBoundedContinuousFunction_le.trans hKF
    have hδr : 0 ≤ δ r := by dsimp only [δ]; positivity
    have hRF : 0 ≤ r ^ (-(2 + (α : ℝ))) := Real.rpow_nonneg hr.le _
    have hRB : 0 ≤ (2 * R r) ^ (1 - (α : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hR₂ : 0 ≤ 2 * R r := by positivity
    dsimp only [R] at hRpos hR₂
    simp only [Real.coe_toNNReal _ hRpos.le, Real.coe_toNNReal _ hR₂]
    change _ ≤ A r * T + ε r * ‖w‖
    let Z := (1 + MB + 4 * δ r) * T
    let F := (1 + ((2 * R r) ^ (1 - (α : ℝ)) * MB + KB) + 4 * Ka) * T +
      4 * δ r * ‖w‖
    have hZ : ‖f.toBoundedContinuousFunction‖ + ‖(w.val i).val.2.1‖ * MB +
        4 * δ r * ‖(w.val i).val.2.2.toBoundedContinuousFunction‖ ≤ Z := by
      calc
        _ ≤ T + T * MB + 4 * δ r * T := by gcongr
        _ = _ := by dsimp only [Z]; ring
    have hFbound : ‖f‖ +
      (‖(w.val i).val.2.2.toBoundedContinuousFunction‖ * (2 * R r) ^ (1 - (α : ℝ)) * MB +
        ‖(w.val i).val.2.1‖ * KB) +
      4 * (δ r * ‖(w.val i).val.2.2‖ + Ka * ‖(w.val i).val.2.2.toBoundedContinuousFunction‖) ≤ F := by
      calc
        _ ≤ T + (T * (2 * R r) ^ (1 - (α : ℝ)) * MB + T * KB) +
          4 * (δ r * ‖w‖ + Ka * T) := by gcongr
        _ = _ := by dsimp only [F]; ring
    calc
      _ ≤ (√lam)⁻¹ ^ 2 * (C * (r ^ (-(2 + (α : ℝ))) * (T + Z * (2 * r) ^ 2) +
          F * W)) * (√lam)⁻¹ ^ (α : ℝ) := by
        dsimp only [δ, R, W] at hZ hFbound ⊢
        gcongr
      _ = _ := by dsimp only [Z, F, A, ε, D]; ring

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceLinearized_boundaryPatch_estimate
