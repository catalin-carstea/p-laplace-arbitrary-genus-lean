import SurfaceLinearizedSchauderCoefficients
import SurfaceDirichletJetOneSided
import SurfaceDirichletCompactReadings
import SurfaceHolderRange
import InteriorJetSchauder
import JetSchauderFirstOrder

noncomputable section

set_option maxHeartbeats 3500000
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
/-- Actual interior chart estimate for the normalized linearized Dirichlet
operator, in terms of the residual norm and the compact continuous readings. -/
theorem exists_surfaceLinearized_interiorPatch_estimate
    (hα : 0 < α) (hα1 : α < 1) {p : ℝ} (hp : 1 < p)
    (hσ : ∀ x, 0 < σ x) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (w̃ w) hnc) i x)
    (i : ι) :
    ∃ A : ℝ → ℝ, (∀ r > 0, 0 ≤ A r) ∧
      ∀ (w : D₀) (x₀ : E) (r : ℝ), 0 < r → r ≤ 1 →
        ball x₀ (2 * r) ⊆ (c i).coordinateClosure →
        HolderOnWith (A r * (‖L w‖ + ‖surfaceDirichletContinuousReadingsL c w‖)).toNNReal α
          (surfaceJetSecond c (w̃ w) i) (closedBall x₀ r) := by
  obtain ⟨a, b, lam, Lam, Ka, KB, MB, hEll, -, hKa, hKB, hMB, hEq⟩ :=
    exists_surfaceJetLinearized_schauderCoefficients c hc horient coeff hα1.le hp hσ z₀ hnc i
  obtain ⟨C, hC, hest⟩ := exists_holderOnWith_hessian_ball_of_actualJets hα hα1 lam Lam Ka
  let A (r : ℝ) := C * (r ^ (-(2 + (α : ℝ))) + 1 + (4 * r) ^ (1 - (α : ℝ)) * MB + KB)
  refine ⟨A, fun r hr => by dsimp [A]; positivity, ?_⟩
  intro w x₀ r hr hr1 hP
  let P := ball x₀ (2 * r)
  let f := (L w).val i
  let F := domainRead (c i).coordinateClosure f.toBoundedContinuousFunction
  let u := surfaceJetChartValue c (w̃ w) i
  let d := surfaceJetFirst c (w̃ w) i
  let h := surfaceJetSecond c (w̃ w) i
  let Mu := ‖(w.val i).val.1‖₊
  let MD := ‖(w.val i).val.2.1‖₊
  let MH := ‖(w.val i).val.2.2.toBoundedContinuousFunction‖₊
  let T := ‖L w‖ + ‖surfaceDirichletContinuousReadingsL c w‖
  have hP' : P ⊆ (c i).domain := by
    rw [← (c i).interior_coordinateClosure_eq_domain (hc i)]
    exact (interior_maximal hP isOpen_ball)
  have hD (x : E) (hx : x ∈ P) : HasFDerivWithinAt u (d x) P x :=
    (surfaceDirichletJet_hasFDerivWithinAt_patches c hc w i hP hx).1
  have hH (x : E) (hx : x ∈ P) : HasFDerivWithinAt d (h x) P x :=
    (surfaceDirichletJet_hasFDerivWithinAt_patches c hc w i hP hx).2
  have hu (x : E) (hx : x ∈ P) : |u x| ≤ Mu := by
    change |domainRead _ ((w̃ w).val i).val.1 x| ≤ _
    rw [domainRead_of_mem _ _ (hP hx)]
    exact (w.val i).val.1.norm_coe_le_norm ⟨x, hP hx⟩
  have hd (x : E) (hx : x ∈ P) : ‖d x‖ ≤ MD := by
    change ‖domainRead _ ((w̃ w).val i).val.2.1 x‖ ≤ _
    rw [domainRead_of_mem _ _ (hP hx)]
    exact (w.val i).val.2.1.norm_coe_le_norm ⟨x, hP hx⟩
  have hh (x : E) (hx : x ∈ P) : ‖h x‖ ≤ MH := by
    change ‖domainRead _ ((w̃ w).val i).val.2.2.toBoundedContinuousFunction x‖ ≤ _
    rw [domainRead_of_mem _ _ (hP hx)]
    exact (w.val i).val.2.2.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hP hx⟩
  have hdiam (x : E) (hx : x ∈ P) (y : E) (hy : y ∈ P) : dist x y ≤ (4 * r).toNNReal := by
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (dist_triangle_right x y x₀).trans (by linarith)
  obtain ⟨-, hdrift⟩ := jetFirstOrder_bounds_on_convex (convex_ball x₀ (2 * r)) hα1.le hdiam
    (hKB.mono hP) (fun x hx => hMB x (hP hx)) hH hd hh
  have hF : HolderOnWith ‖f‖₊ α F P := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    unfold F
    rw [domainRead_of_mem _ _ (hP hx), domainRead_of_mem _ _ (hP hy)]
    exact f.holderWith_nnnorm.dist_le ⟨x, hP hx⟩ ⟨y, hP hy⟩
  let f₁ (x : E) := F x - d x (b x)
  have hf₁ : HolderOnWith (‖f‖₊ + (MH * (4 * r).toNNReal ^ (1 - (α : ℝ)) * MB + MD * KB)) α f₁ P := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hdis : dist (f₁ x) (f₁ y) ≤ dist (F x) (F y) + dist (d x (b x)) (d y (b y)) := by
      simpa only [f₁, sub_eq_add_neg, dist_neg_neg] using dist_add_add_le (F x) (-d x (b x)) (F y) (-d y (b y))
    refine hdis.trans ?_
    rw [NNReal.coe_add, add_mul]
    exact add_le_add (hF.dist_le hx hy) (hdrift.dist_le hx hy)
  have hEq₁ (x : E) (hx : x ∈ P) : contractEllipticJet (a x) (h x) = f₁ x := by
    have he := (hL w i ⟨x, hP hx⟩ (hP' hx)).trans (hEq (w̃ w) x (hP' hx))
    change _ = F x - d x (b x)
    unfold F
    rw [domainRead_of_mem _ _ (hP hx)]
    exact eq_sub_of_add_eq he.symm
  have hscale : Ka * r ^ (α : ℝ) ≤ (Ka : ℝ) := by
    have h := Real.rpow_le_rpow hr.le hr1 α.coe_nonneg
    simpa only [Real.one_rpow, mul_one] using mul_le_mul_of_nonneg_left h Ka.coe_nonneg
  have hloc := hest hr (hEll.mono_set hP) (fun k l => (hKa k l).mono hP) hscale hu hD hH
    ⟨_, holderOnWith_surfaceDirichletJetSecond_patch c w i hP⟩ hf₁ hEq₁
  apply hloc.mono_const
  apply Real.toNNReal_mono
  push_cast
  have hRchart : ‖surfaceDirichletContinuousReadingsL c w i‖ ≤
      ‖surfaceDirichletContinuousReadingsL c w‖ := norm_le_pi_norm (surfaceDirichletContinuousReadingsL c w) i
  have hcompact : ‖surfaceDirichletContinuousReadingsL c w‖ ≤ T := le_add_of_nonneg_left (norm_nonneg _)
  have hTf : ‖L w‖ ≤ T := le_add_of_nonneg_right (norm_nonneg _)
  have hU : (Mu : ℝ) ≤ T :=
    (norm_fst_le (surfaceDirichletContinuousReadingsL c w i)).trans (hRchart.trans hcompact)
  have hG₀ : (MD : ℝ) ≤ T :=
    (norm_fst_le (surfaceDirichletContinuousReadingsL c w i).2).trans
      ((norm_snd_le _).trans (hRchart.trans hcompact))
  have hH₀ : (MH : ℝ) ≤ T :=
    (norm_snd_le (surfaceDirichletContinuousReadingsL c w i).2).trans
      ((norm_snd_le _).trans (hRchart.trans hcompact))
  have hKF : ‖f‖ ≤ T := (norm_le_pi_norm (L w).val i).trans hTf
  have hRpos : 0 ≤ 4*r := by positivity
  simp only [Real.coe_toNNReal _ hRpos]
  change _ ≤ A r * T
  calc
    _ ≤ C * (r ^ (-(2 + (α : ℝ))) * T + (T + (T * (4 * r) ^ (1 - (α : ℝ)) * MB + T * KB))) := by
      gcongr
    _ = _ := by dsimp only [A]; ring

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceLinearized_interiorPatch_estimate
