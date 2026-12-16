import PlanarPoissonSmoothBounds
import ClosedHolderJets
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 185000

open Function Filter Set Metric InnerProductSpace Laplacian TauCeti
open scoped ContDiff Topology NNReal BoundedContinuousFunction BigOperators

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] D

local instance : NormedAddCommGroup H := ContinuousLinearMap.toNormedAddCommGroup

private theorem compact_closure_range_of_modulus {X Y : Type*} [MetricSpace X]
    [CompactSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
    (v : ℕ → X →ᵇ Y) (B : ℝ) (hb : ∀ n x, ‖v n x‖ ≤ B)
    (w : ℝ → ℝ) (hw : ContinuousAt w 0) (hw₀ : w 0 = 0)
    (hm : ∀ n x y, dist (v n x) (v n y) ≤ w (dist x y)) :
    IsCompact (closure (range v)) := by
  apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 B) (isCompact_closedBall _ _)
  · rintro _ x ⟨n, rfl⟩
    exact mem_closedBall_zero_iff.2 (hb n x)
  · intro x
    refine Metric.equicontinuousAt_of_continuity_modulus (fun y : X => w (dist x y)) ?_ _ ?_
    · have hs : Tendsto (fun y : X => dist x y) (𝓝 x) (𝓝 0) := by
        simpa using (continuous_const.dist continuous_id :
          Continuous (fun y : X => dist x y)).tendsto x
      rw [← hw₀]
      exact hw.tendsto.comp hs
    · exact Eventually.of_forall fun y g => by
        obtain ⟨n, hn⟩ := g.2
        rw [← hn]
        exact hm n x y

private theorem planar_laplacian_eq_sum (v : E → ℝ) (x : E) :
    Δ v x = ∑ i : Fin 2, fderiv ℝ (fderiv ℝ v) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- A compact Hölder jet limit of smooth Dirichlet solutions solves the limiting Poisson
equation with the same zero values on the prescribed subset of the ball. -/
theorem exists_planarPoisson_of_smooth_sequence
    {α : ℝ≥0} (hα : 0 < α) {t : ℝ} {f : E → ℝ} {B : Set E}
    (u : ℕ → E → ℝ) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hzero : ∀ n, EqOn (u n) 0 (B ∩ closedBall 0 t))
    (hΔ : ∀ x ∈ ball (0 : E) t, Tendsto (fun n => Δ (u n) x) atTop (𝓝 (f x)))
    (Mu Md Mh K : ℝ≥0)
    (huM : ∀ n x, x ∈ closedBall 0 t → ‖u n x‖ ≤ Mu)
    (hdM : ∀ n x, x ∈ closedBall 0 t → ‖fderiv ℝ (u n) x‖ ≤ Md)
    (hhM : ∀ n x, x ∈ closedBall 0 t → ‖fderiv ℝ (fderiv ℝ (u n)) x‖ ≤ Mh)
    (hhK : ∀ n, HolderOnWith K α (fderiv ℝ (fderiv ℝ (u n))) (closedBall 0 t)) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v (ball 0 t) ∧
      HolderOnWith K α (fderiv ℝ (fderiv ℝ v)) (ball 0 t) ∧
      EqOn (Δ v) f (ball 0 t) ∧ EqOn v 0 (B ∩ closedBall 0 t) ∧
      ∀ x ∈ closedBall 0 t, ‖v x‖ ≤ Mu := by
  let S : Set E := closedBall 0 t
  let U : Set E := ball 0 t
  have hUS : U ⊆ S := ball_subset_closedBall
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let d (n : ℕ) : E → D := fderiv ℝ (u n)
  let h (n : ℕ) : E → H := fderiv ℝ (d n)
  have hcD (n : ℕ) : ContDiff ℝ ∞ (d n) := (hu n).fderiv_right (by simp)
  have hcH (n : ℕ) : Continuous (h n) := (hcD n).continuous_fderiv (by simp)
  let Uc (n : ℕ) : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => u n x, (hu n).continuous.comp continuous_subtype_val⟩
  let Dc (n : ℕ) : S →ᵇ D := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => d n x, (hcD n).continuous.comp continuous_subtype_val⟩
  let Hc (n : ℕ) : S →ᵇ H := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => h n x, (hcH n).comp continuous_subtype_val⟩
  have hDu (n : ℕ) (x : E) : HasFDerivAt (u n) (d n x) x :=
    ((hu n).differentiable (by simp) x).hasFDerivAt
  have hHd (n : ℕ) (x : E) : HasFDerivAt (d n) (h n x) x :=
    ((hcD n).differentiable (by simp) x).hasFDerivAt
  have hcu : IsCompact (closure (range Uc)) := by
    apply compact_closure_range_of_modulus Uc Mu (fun n x => huM n x x.2)
      (fun r => (Md : ℝ) * r) (by fun_prop) (mul_zero _)
    intro n x y
    exact ((convex_closedBall _ _).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z _ => (hDu n z).hasFDerivWithinAt) (hdM n)).dist_le_mul x x.2 y y.2
  have hcd : IsCompact (closure (range Dc)) := by
    apply compact_closure_range_of_modulus Dc Md (fun n x => hdM n x x.2)
      (fun r => (Mh : ℝ) * r) (by fun_prop) (mul_zero _)
    intro n x y
    exact ((convex_closedBall _ _).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z _ => (hHd n z).hasFDerivWithinAt) (hhM n)).dist_le_mul x x.2 y y.2
  have hα' : (0 : ℝ) < α := hα
  have hch : IsCompact (closure (range Hc)) := by
    apply compact_closure_range_of_modulus Hc Mh (fun n x => hhM n x x.2)
      (fun r => (K : ℝ) * r ^ (α : ℝ))
    · exact continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inr hα'.le)))
    · rw [Real.zero_rpow hα'.ne', mul_zero]
    · exact fun n x y => (hhK n).dist_le x.2 y.2
  let J n := (Uc n, Dc n, Hc n)
  have hc := hcu.prod (hcd.prod hch)
  have hm (n : ℕ) : J n ∈ closure (range Uc) ×ˢ closure (range Dc) ×ˢ closure (range Hc) :=
    ⟨subset_closure (mem_range_self n), subset_closure (mem_range_self n),
      subset_closure (mem_range_self n)⟩
  obtain ⟨q, _, φ, hφ, hJ⟩ := hc.tendsto_subseq hm
  have h1 : Tendsto (fun n => (Uc (φ n), Dc (φ n))) atTop (𝓝 (q.1, q.2.1)) :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto q).comp hJ
  have h2 : Tendsto (fun n => (Dc (φ n), Hc (φ n))) atTop (𝓝 (q.2.1, q.2.2)) :=
    (continuous_snd.tendsto q).comp hJ
  have h1' := (isClosed_domainDerivativeGraph (Y := ℝ) S isOpen_ball hUS id
    uniformContinuous_id).mem_of_tendsto h1 (Eventually.of_forall fun n => by
      intro x hx
      have he : domainRead S (Uc (φ n)) =ᶠ[𝓝 x] u (φ n) :=
        (isOpen_ball.eventually_mem hx).mono fun y hy => domainRead_of_mem _ _ (hUS hy)
      rw [domainRead_of_mem _ _ (hUS hx)]
      exact (hDu (φ n) x).congr_of_eventuallyEq he)
  have h2' := (isClosed_domainDerivativeGraph (Y := D) S isOpen_ball hUS id
    uniformContinuous_id).mem_of_tendsto h2 (Eventually.of_forall fun n => by
      intro x hx
      have he : domainRead S (Dc (φ n)) =ᶠ[𝓝 x] d (φ n) :=
        (isOpen_ball.eventually_mem hx).mono fun y hy => domainRead_of_mem _ _ (hUS hy)
      rw [domainRead_of_mem _ _ (hUS hx)]
      exact (hHd (φ n) x).congr_of_eventuallyEq he)
  let v := domainRead S q.1
  let dv := domainRead S q.2.1
  let hv := domainRead S q.2.2
  have hd : ∀ x ∈ U, HasFDerivAt v (dv x) x := h1'
  have hh : ∀ x ∈ U, HasFDerivAt dv (hv x) x := h2'
  have heD : EqOn (fderiv ℝ v) dv U := fun x hx => (hd x hx).fderiv
  have heH : EqOn (fderiv ℝ dv) hv U := fun x hx => (hh x hx).fderiv
  have heH' : EqOn (fderiv ℝ (fderiv ℝ v)) hv U := by
    intro x hx
    have he : fderiv ℝ v =ᶠ[𝓝 x] dv :=
      (isOpen_ball.eventually_mem hx).mono fun _ hy => heD hy
    rw [he.fderiv_eq (𝕜 := ℝ)]
    exact heH hx
  have hptV (x : S) : Tendsto (fun n => u (φ n) x) atTop (𝓝 (q.1 x)) :=
    (((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_fst).tendsto q).comp hJ
  have hptH (x : S) : Tendsto (fun n => h (φ n) x) atTop (𝓝 (q.2.2 x)) :=
    ((((BoundedContinuousFunction.lipschitz_eval_const x).continuous).comp
       (continuous_snd.comp continuous_snd)).tendsto q).comp hJ
  have hHK : HolderOnWith K α hv U := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    simp only [hv, domainRead_of_mem _ _ (hUS hx), domainRead_of_mem _ _ (hUS hy)]
    exact le_of_tendsto ((hptH ⟨x, hUS hx⟩).dist (hptH ⟨y, hUS hy⟩))
      (Eventually.of_forall fun n => (hhK (φ n)).dist_le (hUS hx) (hUS hy))
  have hdC : ContDiffOn ℝ (0 + 1) dv U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨fun x hx => (hh x hx).differentiableAt.differentiableWithinAt, by simp,
        (contDiffOn_zero.mpr (hHK.continuousOn hα)).congr heH⟩
  have hvC : ContDiffOn ℝ ((0 + 1) + 1) v U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, hdC.congr heD⟩
  refine ⟨v, hvC, ?_, ?_, ?_, ?_⟩
  · apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [heH' hx, heH' hy]
    exact hHK.dist_le hx hy
  · intro x hx
    have ht := (hΔ x hx).comp hφ.tendsto_atTop
    have hT (i : Fin 2) :
        Tendsto (fun n => h (φ n) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
          atTop (𝓝 (hv x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) := by
      simp only [hv, domainRead_of_mem _ _ (hUS hx)]
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ D (EuclideanSpace.single i 1)).continuous.tendsto _).comp
          (hptH ⟨x, hUS hx⟩))
    have ht' := tendsto_finsetSum Finset.univ (fun i _ => hT i)
    rw [planar_laplacian_eq_sum, heH' hx]
    exact tendsto_nhds_unique ht' (by simpa only [planar_laplacian_eq_sum, Function.comp_def, h, d] using ht)
  · intro x hx
    change v x = 0
    unfold v
    rw [domainRead_of_mem S _ hx.2]
    exact tendsto_nhds_unique_of_eventuallyEq (hptV ⟨x, hx.2⟩) tendsto_const_nhds
      (Eventually.of_forall fun n => hzero (φ n) hx)
  · intro x hx
    change ‖domainRead S (⇑q.1) x‖ ≤ _
    rw [domainRead_of_mem S _ hx]
    exact le_of_tendsto (hptV ⟨x, hx⟩).norm (Eventually.of_forall fun n => huM (φ n) x hx)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_planarPoisson_of_smooth_sequence
