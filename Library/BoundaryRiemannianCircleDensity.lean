import SurfaceCircleFixedMeasure
import BoundaryCapParametrizationDiffeomorph
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Backport.CurveVelocityLift
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

noncomputable section

set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency false

open Bundle Function MeasureTheory Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold NNReal

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ)

variable {N ι : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace E₁ N] [IsManifold IB ∞ N] [RiemannianBundle (fun x : N => TangentSpace IB x)]
    [IsContinuousRiemannianBundle E₁ (fun x : N => TangentSpace IB x)]
    [MeasurableSpace N] [BorelSpace N] [Fintype ι]

omit [T2Space N] [CompactSpace N] [IsManifold IB ∞ N]
  [IsContinuousRiemannianBundle E₁ (fun x : N => TangentSpace IB x)]
  [MeasurableSpace N] [BorelSpace N] in
private theorem jacobian_eq_speed (γ : ℝ → N) (t : ℝ) :
    riemannianJacobian (I := IB) (Module.Basis.singleton (Fin 1) ℝ) γ t = ‖curveVelocity IB γ t‖ := by
  rw [riemannianJacobian_unique, Module.Basis.singleton_apply, curveVelocity_apply]

omit [T2Space N] in
private theorem map_partial_speed (Φ : PartialDiffeomorph IR IB ℝ N 1) :
    Measure.map Φ (((volume : Measure ℝ).restrict Φ.source).withDensity
      (fun t => ‖curveVelocity IB Φ t‖ₑ)) = (riemannianVolume IB N).restrict Φ.target := by
  have hd : Module.finrank ℝ E₁ = 1 := by simp
  simpa only [Module.Basis.addHaar_singleton, jacobian_eq_speed, ofReal_norm] using
    Φ.map_withDensity_riemannianJacobian (Module.Basis.singleton (Fin 1) ℝ)
      ((Module.finrank_self ℝ).trans hd.symm)

omit [T2Space N] in
private theorem map_speed_period {γ : ℝ → N}
    (hγ : IsLocalDiffeomorph IR IB ∞ γ) (hper : Periodic γ 1)
    (hInj : InjOn γ (Ioo 0 1)) :
    Measure.map γ (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
      (fun t => ‖curveVelocity IB γ t‖ₑ)) =
      (riemannianVolume IB N).restrict (range γ) := by
  have hrange : range γ = insert (γ (0 + 1)) (γ '' Ioo 0 (0 + 1)) := by
    rw [← hper.image_Ioc (zero_lt_one : (0 : ℝ) < 1) 0, ← insert_right_Ioo (by norm_num :
      (0 : ℝ) < 0 + 1), image_insert_eq]
  rw [hrange, Measure.restrict_congr_set (insert_ae_eq_self _ _),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h := map_partial_speed
    (((hγ.isLocalDiffeomorphOn _).partialDiffeomorphOfInjOn isOpen_Ioo hInj).ofLE
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  rw [PartialDiffeomorph.ofLE_toPartialEquiv,
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target] at h
  simpa only [zero_add] using h

/-- The same Riemannian boundary measure reads as the continuous positive
angular speed density on each circle, including across all period cuts. -/
theorem exists_circleDensity_of_riemannianVolume
    (e : ι → C(Circle,N)) (he : ∀ i, IsLocalDiffeomorph IB IB ∞ (e i))
    (hInjective : ∀ i, Injective (e i))
    (hDisjoint : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hCover : (⋃ i, range (e i)) = univ) :
    ∃ density : ι → Circle → ℝ≥0, (∀ i, Continuous (density i)) ∧
      (∀ i z, 0 < density i z) ∧
      circleComponentMeasuredBoundary (fun i => e i) density = riemannianVolume IB N := by
  let γ (i : ι) : ℝ → N := e i ∘ standardBoundaryCircle
  have hStandard : IsLocalDiffeomorph IR IB ∞ standardBoundaryCircle := by
    let C := surfaceBoundaryCoordinate
    have h : IsLocalDiffeomorph IR IB ∞
        ((fun x : E₁ => standardBoundaryCircle (C x)) ∘ C.symm) := fun t =>
      (C.symm.toDiffeomorph.isLocalDiffeomorph t).comp
        (hg := isLocalDiffeomorph_standardBoundaryCoordinate (C.symm t))
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h
  have hγ (i : ι) : IsLocalDiffeomorph IR IB ∞ (γ i) :=
    fun t => (hStandard t).comp (hg := he i (standardBoundaryCircle t))
  have hp (i : ι) : Periodic (γ i) 1 := by
    intro t
    simp only [γ,Function.comp_apply,standardBoundaryCircle,mul_add,mul_one,
      Circle.exp_add,Circle.exp_two_pi]
  let speed (i : ι) (t : ℝ) : ℝ≥0 := ‖curveVelocity IB (γ i) t‖₊
  have hSpeedPos (i : ι) (t : ℝ) : 0 < speed i t := by
    apply NNReal.coe_pos.mp
    change 0 < ‖curveVelocity IB (γ i) t‖
    rw [norm_pos_iff, curveVelocity_apply]
    intro hz
    apply (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ((hγ i t).isInvertible_mfderiv (by simp)).injective (hz.trans (map_zero _).symm)
  have hSpeedCont (i : ι) : Continuous (speed i) := by
    have hγ₁ : ContMDiff IR IB 1 (γ i) := (hγ i).contMDiff.of_le (by simp)
    apply NNReal.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t => ‖curveVelocity IB (γ i) t‖)
    have hC := (TauCeti.continuous_norm_bundle E₁ (fun x : N => TangentSpace IB x)).comp
      hγ₁.continuous_curveVelocityLift
    have hEq : (fun z : TangentBundle IB N => ‖z.snd‖) ∘ curveVelocityLift IB (γ i) =
        (fun t => ‖curveVelocity IB (γ i) t‖) := by
      funext t
      rw [Function.comp_apply,curveVelocityLift_apply]
    rw [← hEq]
    exact hC
  have hSpeedPer (i : ι) : Periodic (speed i) 1 := by
    intro t
    have hVel : (curveVelocity IB (γ i) (t + 1) : E₁) = curveVelocity IB (γ i) t :=
      (hp i).curveVelocity_add
    let tangent (y : N) (v : E₁) : TangentBundle IB N := TotalSpace.mk' E₁ y v
    have hLift : curveVelocityLift IB (γ i) (t + 1) = curveVelocityLift IB (γ i) t :=
      congrArg₂ tangent (hp i t) hVel
    exact congrArg (fun w : TangentBundle IB N => ‖w.snd‖₊) hLift
  let angular : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let density (i : ι) : Circle → ℝ≥0 := (hSpeedPer i).lift ∘ angular.symm
  have hRead (i : ι) (t : ℝ) : density i (standardBoundaryCircle t) = speed i t := by
    have ht : angular (t : UnitAddCircle) = standardBoundaryCircle t := by
      simp [angular,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
        standardBoundaryCircle]
    rw [← ht]
    exact congrArg (hSpeedPer i).lift (angular.symm_apply_apply _) |>.trans
      ((hSpeedPer i).lift_coe t)
  have hdCont (i : ι) : Continuous (density i) :=
    ((hSpeedCont i).quotient_liftOn' _).comp angular.symm.continuous
  have hSurj : Surjective standardBoundaryCircle := by
    intro z
    obtain ⟨t,ht⟩ := Circle.exp_surjective z
    have hTwo : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact ⟨t / (2 * Real.pi), by simpa only [standardBoundaryCircle, mul_div_cancel₀ _ hTwo] using ht⟩
  have hdPos (i : ι) (z : Circle) : 0 < density i z := by
    obtain ⟨s,hs⟩ := hSurj z
    rw [← hs, hRead]
    exact hSpeedPos i s
  have hRange (i : ι) : range (γ i) = range (e i) := by
    change range ((e i : Circle → N) ∘ standardBoundaryCircle) = _
    rw [range_comp, hSurj.range_eq, image_univ]
  have hW (i : ι) : (fun t : ℝ => (density i (Circle.exp ((2 * Real.pi) * t)) : ℝ≥0∞)) =
      (fun t => ‖curveVelocity IB (γ i) t‖ₑ) := by
    funext t
    change (density i (standardBoundaryCircle t) : ℝ≥0∞) = _
    rw [hRead]
    rfl
  refine ⟨density,hdCont,hdPos,?_⟩
  rw [circleComponentMeasuredBoundary_eq_period (fun i => e i) (fun i => (e i).continuous)
    density hdCont (fun _ => (0 : ℝ))]
  calc
    _ = ∑ i, (riemannianVolume IB N).restrict (range (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hγEq : (fun t : ℝ => e i (Circle.exp ((2 * Real.pi) * t))) = γ i := rfl
      rw [hγEq,zero_add,hW i,← hRange i]
      exact map_speed_period (hγ i) (hp i) ((hInjective i).comp_injOn standardBoundaryCircle_injOn)
    _ = _ := by
      rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hDisjoint]
      · rw [hCover,Measure.restrict_univ]
      · intro i
        exact (isCompact_range (e i).continuous).isClosed.measurableSet

omit [T2Space N] [CompactSpace N] [ChartedSpace E₁ N] [IsManifold IB ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace IB x)]
  [IsContinuousRiemannianBundle E₁ (fun x : N => TangentSpace IB x)] in
private theorem circleMeasure_mulDensity
    (e : ι → C(Circle,N)) (density : ι → Circle → ℝ≥0)
    (hDensity : ∀ i, Continuous (density i)) (q : N → ℝ≥0) (hq : Continuous q) :
    circleComponentMeasuredBoundary (fun i => e i) (fun i z => density i z * q (e i z)) =
      (circleComponentMeasuredBoundary (fun i => e i) density).withDensity
        (fun y => (q y : ℝ≥0∞)) := by
  unfold circleComponentMeasuredBoundary
  simp only [← Measure.sum_fintype, withDensity_sum]
  congr 1
  funext i
  let f : UnitAddCircle → N := e i ∘ AddCircle.toCircle
  let a : UnitAddCircle → ℝ≥0∞ := fun z => density i (AddCircle.toCircle z)
  let b : N → ℝ≥0∞ := fun y => q y
  have hf : Measurable f := ((e i).continuous.comp AddCircle.continuous_toCircle).measurable
  have ha : Measurable a :=
    ((hDensity i).comp AddCircle.continuous_toCircle).measurable.coe_nnreal_ennreal
  have hb : Measurable b := hq.measurable.coe_nnreal_ennreal
  simp only [ENNReal.coe_mul]
  change Measure.map f (volume.withDensity (a * (b ∘ f))) =
    (Measure.map f (volume.withDensity a)).withDensity b
  rw [withDensity_mul volume ha (hb.comp hf)]
  ext B hB
  rw [Measure.map_apply hf hB, withDensity_apply _ (hf hB), withDensity_apply _ hB]
  exact (setLIntegral_map hB hb hf).symm

/-- If the prescribed measure is a positive continuous weighting of the
boundary Riemannian length, the circle measure reads that very measure. -/
theorem exists_circleDensity_of_weighted_riemannianVolume
    (e : ι → C(Circle,N)) (he : ∀ i, IsLocalDiffeomorph IB IB ∞ (e i))
    (hInjective : ∀ i, Injective (e i))
    (hDisjoint : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hCover : (⋃ i, range (e i)) = univ) (μ : Measure N)
    (q : N → ℝ≥0) (hq : Continuous q) (hqPos : ∀ y, 0 < q y)
    (hμ : (riemannianVolume IB N).withDensity (fun y => (q y : ℝ≥0∞)) = μ) :
    ∃ density : ι → Circle → ℝ≥0, (∀ i, Continuous (density i)) ∧
      (∀ i z, 0 < density i z) ∧
      circleComponentMeasuredBoundary (fun i => e i) density = μ := by
  obtain ⟨density,hDensity,hDensityPos,hMeasure⟩ :=
    exists_circleDensity_of_riemannianVolume e he hInjective hDisjoint hCover
  refine ⟨fun i z => density i z * q (e i z), fun i => (hDensity i).mul (hq.comp (e i).continuous),
    fun i z => mul_pos (hDensityPos i z) (hqPos _), ?_⟩
  rw [circleMeasure_mulDensity e density hDensity q hq, hMeasure, hμ]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_circleDensity_of_riemannianVolume

#print axioms PLaplaceGenus.exists_circleDensity_of_weighted_riemannianVolume
