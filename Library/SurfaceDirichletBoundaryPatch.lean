import SurfaceDirichletJetOneSided
import SurfaceDirichletCompactReadings
import DirichletDriftHalfBallSchauder

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 175000

open Filter Function Set TauCeti Metric
open scoped NNReal ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

local notation "E" => ChartPlane
local notation "D₀" => SurfaceDirichletJets α c
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] G
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

private theorem interior_flatPositive_ball_nonempty {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hface : x₀ 0 = 0) :
    (interior (flatPositive (flatCoordinateL 0) (ball x₀ R))).Nonempty := by
  let e := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let y := x₀ + (R / 2) • e
  have hyB : y ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm]
    change ‖x₀ + (R / 2) • e - x₀‖ < R
    rw [add_sub_cancel_left, norm_smul]
    simpa only [e, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hR)] using
      half_lt_self hR
  have hys : 0 < y 0 := by
    simpa [y, e, hface] using (half_pos hR)
  refine ⟨y, mem_interior_iff_mem_nhds.2 ?_⟩
  exact Filter.mem_of_superset
    ((isOpen_ball.inter (isOpen_lt (continuous_const : Continuous (fun _ : E => (0 : ℝ))) (flatCoordinateL 0).continuous)).mem_nhds
      ⟨hyB, hys⟩) fun v hv => ⟨hv.1, show 0 ≤ flatCoordinateL 0 v from (show 0 < flatCoordinateL 0 v from hv.2).le⟩

include hc in
/-- The checked flat boundary estimate on a trimmed surface chart. It uses the
actual first and second Dirichlet readings. An elliptic equation supplied on
the open core extends to the flat face by continuity. -/
theorem exists_surfaceDirichletJet_boundaryPatch_Schauder
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : D₀) (i : ι) {lam Lam r : ℝ}, 0 < lam → 0 < Lam → 0 < r →
      ∀ (x₀ : E), x₀ 0 = 0 →
      ∀ {a : E → Matrix (Fin 2) (Fin 2) ℝ} {b : E → E}
        {Ka KB MB : ℝ≥0} (f : HolderSpace α (c i).coordinateClosure ℝ),
      (let R := √Lam * (4 * r)
       let P := flatPositive (flatCoordinateL 0) (ball x₀ R)
       let d := surfaceJetFirst c (w̃ w) i
       let h := surfaceJetSecond c (w̃ w) i
       let Mu := ‖(w.val i).val.1‖₊
       let MD := ‖(w.val i).val.2.1‖₊
       let MH := ‖(w.val i).val.2.2.toBoundedContinuousFunction‖₊
       let KH := ‖(w.val i).val.2.2‖₊
       let Mf := ‖f.toBoundedContinuousFunction‖₊
       let Kf := ‖f‖₊
       let δ := Ka * R.toNNReal ^ (α : ℝ)
       let Mg := Mf + MD * MB + 4 * δ * MH
       let Kg := Kf + (MH * (2 * R).toNNReal ^ (1 - (α : ℝ)) * MB + MD * KB) +
         4 * (δ * KH + Ka * MH)
       P ⊆ (c i).coordinateClosure →
       (a x₀).IsHermitian →
       (∀ x : E, lam * ‖x‖ ^ 2 ≤ (a x₀).toQuadraticForm' x) →
       (∀ x : E, (a x₀).toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) →
       (∀ k l, HolderOnWith Ka α (fun x => a x k l) P) →
       HolderOnWith KB α b P →
       (∀ x ∈ P, ‖b x‖ ≤ MB) →
       (∀ x ∈ P ∩ (c i).domain, contractEllipticJet (a x) (h x) + d x (b x) =
          domainRead (c i).coordinateClosure f.toBoundedContinuousFunction x) →
       HolderOnWith
         (((√lam)⁻¹) ^ 2 *
           (C * (r ^ (-(2 + (α : ℝ))) * (Mu + Mg * (2 * r) ^ 2) +
             Kg * (√Lam) ^ (α : ℝ))) *
           ((√lam)⁻¹) ^ (α : ℝ)).toNNReal α
         h (flatPositive (flatCoordinateL 0) (closedBall x₀ (√lam * r)))) := by
  obtain ⟨C, hC, hest⟩ := exists_holderOnWith_dirichletDrift_hessian_flatHalfBall 0 hα hα1
  refine ⟨C, hC, ?_⟩
  intro w i lam Lam r hlam hLam hr x₀ hx₀ a b Ka KB MB f
  dsimp only
  intro hP hHerm hlo hhi hKa hKB hMB hEq
  let R := √Lam * (4 * r)
  let U := ball x₀ R
  let P := flatPositive (flatCoordinateL 0) U
  let u := surfaceJetChartValue c (w̃ w) i
  let d := surfaceJetFirst c (w̃ w) i
  let h := surfaceJetSecond c (w̃ w) i
  let F := domainRead (c i).coordinateClosure f.toBoundedContinuousFunction
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 hLam) (by positivity)
  have hconv : Convex ℝ P :=
    (convex_ball _ _).inter (convex_halfSpace_ge (flatCoordinateL 0).toLinearMap.isLinear 0)
  have hSub : interior P ⊆ P ∩ ↑(c i).domain := by
    rw [← (c i).interior_coordinateClosure_eq_domain (hc i)]
    exact subset_inter interior_subset (interior_mono hP)
  have hcl : P ⊆ closure (interior P) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior (interior_flatPositive_ball_nonempty hR hx₀)]
    exact subset_closure
  have hD (x : E) (hx : x ∈ P) : HasFDerivWithinAt u (d x) P x :=
    (surfaceDirichletJet_hasFDerivWithinAt_patches c hc w i hP hx).1
  have hH (x : E) (hx : x ∈ P) : HasFDerivWithinAt d (h x) P x :=
    (surfaceDirichletJet_hasFDerivWithinAt_patches c hc w i hP hx).2
  have hHhol := holderOnWith_surfaceDirichletJetSecond_patch c w i hP
  have hHcont : ContinuousOn h P := hHhol.continuousOn hα
  have hDcont : ContinuousOn d P := fun x hx => (hH x hx).continuousWithinAt
  have hFcont : ContinuousOn F P := (continuousOn_domainRead _ _).mono hP
  have hOpCont : ContinuousOn (fun x => contractEllipticJet (a x) (h x) + d x (b x)) P := by
    apply ContinuousOn.add
    · refine continuousOn_finsetSum (f := fun i₁ x => ∑ j₁,
        a x i₁ j₁ * h x (EuclideanSpace.single i₁ 1) (EuclideanSpace.single j₁ 1))
        Finset.univ fun i₁ _ => ?_
      refine continuousOn_finsetSum (f := fun j₁ x =>
        a x i₁ j₁ * h x (EuclideanSpace.single i₁ 1) (EuclideanSpace.single j₁ 1))
        Finset.univ fun j₁ _ => ?_
      have hEval : ContinuousOn (fun x => h x (EuclideanSpace.single i₁ 1)
          (EuclideanSpace.single j₁ 1)) P :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j₁ 1)).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ G (EuclideanSpace.single i₁ 1)).continuous.comp_continuousOn hHcont)
      exact ((hKa i₁ j₁).continuousOn hα).mul hEval
    · exact hDcont.clm_apply (hKB.continuousOn hα)
  have hEqP : ∀ x ∈ P, contractEllipticJet (a x) (h x) + d x (b x) = F x :=
    (show EqOn (fun x => contractEllipticJet (a x) (h x) + d x (b x)) F (interior P) from
      fun x hx => hEq x (hSub hx)).of_subset_closure hOpCont hFcont interior_subset hcl
  have hu0 (x : E) (hx : x ∈ U) (hk : x 0 = 0) : u x = 0 :=
    surfaceDirichletJet_zero_flatFace c hc w i (hP ⟨hx, hk.ge⟩) hk
  have hMu (x : E) (hx : x ∈ P) : |u x| ≤ ‖(w.val i).val.1‖₊ := by
    change |domainRead _ ((w̃ w).val i).val.1 x| ≤ _
    rw [domainRead_of_mem _ _ (hP hx)]
    exact (w.val i).val.1.norm_coe_le_norm ⟨x, hP hx⟩
  have hMD (x : E) (hx : x ∈ P) : ‖d x‖ ≤ ‖(w.val i).val.2.1‖₊ := by
    change ‖domainRead _ ((w̃ w).val i).val.2.1 x‖ ≤ _
    rw [domainRead_of_mem _ _ (hP hx)]
    exact (w.val i).val.2.1.norm_coe_le_norm ⟨x, hP hx⟩
  have hMH (x : E) (hx : x ∈ P) : ‖h x‖ ≤ ‖(w.val i).val.2.2.toBoundedContinuousFunction‖₊ := by
    change ‖domainRead _ ((w̃ w).val i).val.2.2.toBoundedContinuousFunction x‖ ≤ _
    rw [domainRead_of_mem _ _ (hP hx)]
    exact (w.val i).val.2.2.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hP hx⟩
  have hMf (x : E) (hx : x ∈ P) : |F x| ≤ ‖f.toBoundedContinuousFunction‖₊ := by
    unfold F
    rw [domainRead_of_mem _ _ (hP hx)]
    exact f.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hP hx⟩
  have hFK : HolderOnWith ‖f‖₊ α F P := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    unfold F
    rw [domainRead_of_mem _ _ (hP hx), domainRead_of_mem _ _ (hP hy)]
    exact f.holderWith_nnnorm.dist_le ⟨x, hP hx⟩ ⟨y, hP hy⟩
  exact hest hlam hLam hr x₀ hx₀ hHerm hlo hhi hKa hu0 hMu hD hH
    hHhol hMH hMD hKB hMB hFK hMf hEqP

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceDirichletJet_boundaryPatch_Schauder
