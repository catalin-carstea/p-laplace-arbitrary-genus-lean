import Proof.Glue.G17ECPremises
import BoundaryRiemannianCircleDensity
import ContinuousRiemannianMetricExistence

/-!
# Endpoint clauses for Theorem 1.7: the boundary measure of the curves (`BoundaryMeasure17`)

With any continuous Riemannian metric on the boundary, each curve `γ k` is a periodic local
diffeomorphism `ℝ → ∂M` with continuous positive speed `v_k`, and the Riemannian length is the
push-forward of `v_k dt` (`map_speed_period`, copied from `BoundaryRiemannianCircleDensity`).
The measure `μ` is the Riemannian length weighted by the continuous function `q` with
`q (γ k t) = dens k t / v_k t`; every circle family reads it with a continuous positive density
(`exists_circleDensity_of_weighted_riemannianVolume`).
-/

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti Bundle TauCeti.Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option autoImplicit false

namespace PLaplaceGenus.EndpointClauses17

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

section Copies

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E₁ N] [IsManifold IB ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace IB x)]
    [IsContinuousRiemannianBundle E₁ (fun x : N => TangentSpace IB x)]
    [MeasurableSpace N] [BorelSpace N]

omit [IsManifold IB ∞ N] [IsContinuousRiemannianBundle E₁ (fun x : N => TangentSpace IB x)]
  [MeasurableSpace N] [BorelSpace N] in
/-- Copy of the private `jacobian_eq_speed` (BoundaryRiemannianCircleDensity). -/
theorem jacobian_eq_speedEC (γ : ℝ → N) (t : ℝ) :
    riemannianJacobian (I := IB) (Module.Basis.singleton (Fin 1) ℝ) γ t = ‖curveVelocity IB γ t‖ := by
  rw [riemannianJacobian_unique, Module.Basis.singleton_apply, curveVelocity_apply]

/-- Copy of the private `map_partial_speed` (BoundaryRiemannianCircleDensity). -/
theorem map_partial_speedEC [CompactSpace N] (Φ : PartialDiffeomorph IR IB ℝ N 1) :
    Measure.map Φ (((volume : Measure ℝ).restrict Φ.source).withDensity
      (fun t => ‖curveVelocity IB Φ t‖ₑ)) = (riemannianVolume IB N).restrict Φ.target := by
  have hd : Module.finrank ℝ E₁ = 1 := by simp
  simpa only [Module.Basis.addHaar_singleton, jacobian_eq_speedEC, ofReal_norm] using
    Φ.map_withDensity_riemannianJacobian (Module.Basis.singleton (Fin 1) ℝ)
      ((Module.finrank_self ℝ).trans hd.symm)

/-- Copy of the private `map_speed_period` (BoundaryRiemannianCircleDensity). -/
theorem map_speed_periodEC [CompactSpace N] {γ : ℝ → N}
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
  have h := map_partial_speedEC
    (((hγ.isLocalDiffeomorphOn _).partialDiffeomorphOfInjOn isOpen_Ioo hInj).ofLE
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  rw [PartialDiffeomorph.ofLE_toPartialEquiv,
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target] at h
  simpa only [zero_add] using h

end Copies

section Curves

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

set_option maxHeartbeats 2000000 in
/-- A curve whose tangential chart coordinate has negative derivative is immersed. -/
theorem curve_mfderiv_ne_zero (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (γ : ℝ → M) (hγ : ContMDiff IR HS ∞ γ) (t : ℝ) (hx : γ t ∈ c.source)
    (hneg : deriv (fun s => c.coordinates (γ s) 1) t < 0) : mfderiv IR HS γ t ≠ 0 := by
  intro h0
  have hcoord : MDifferentiableAt HS 𝓘(ℝ, E) c.coordinates (γ t) :=
    ((c.chart.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) hc)).contMDiffAt
      (c.chart.open_source.mem_nhds (c.source_subset hx))).mdifferentiableAt (by simp)
  have hγd : MDifferentiableAt IR HS γ t := hγ.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp t hcoord hγd
  rw [h0, ContinuousLinearMap.comp_zero] at hcomp
  have hfd : MDifferentiableAt IR 𝓘(ℝ, E) (c.coordinates ∘ γ) t := hcoord.comp t hγd
  rw [mdifferentiableAt_iff_differentiableAt] at hfd
  rw [mfderiv_eq_fderiv] at hcomp
  have hF : fderiv ℝ (c.coordinates ∘ γ) t = 0 :=
    ContinuousLinearMap.ext_ring (congrArg (fun F => F 1) hcomp :)
  have hL := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := (c.coordinates ∘ γ) t)).comp
    t hfd.hasFDerivAt
  rw [hF, ContinuousLinearMap.comp_zero] at hL
  have hd := hL.hasDerivAt.deriv
  have : deriv (fun s => c.coordinates (γ s) 1) t = 0 := by
    rw [show (fun s => c.coordinates (γ s) 1) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ (c.coordinates ∘ γ) from rfl, hd]
    simp
  linarith

/-- A continuous linear map out of `ℝ` that is not zero is injective. -/
theorem injective_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℝ →L[ℝ] V) (hL : L ≠ 0) : Injective L := by
  have h1 : L 1 ≠ 0 := fun h => hL (ContinuousLinearMap.ext_ring (by simpa using h))
  intro a b hab
  have : (a - b) • L 1 = 0 := by
    rw [sub_smul, ← L.map_smul, ← L.map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab,
      sub_self]
  rcases smul_eq_zero.mp this with h | h
  · linarith [sub_eq_zero.mp h]
  · exact absurd h h1

end Curves

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- **`BoundaryMeasure17`.** -/
theorem boundaryMeasure17 : BoundaryMeasure17 := by
  intro M _ _ _ _ _ _ _ ι κ _ c hc hcover γ dens hyp hγboundary
  let : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
  obtain ⟨hγ, hγper, hγinj, hγcover, hγpos, hdens, hdensper, hdenspos⟩ := hyp
  let B := ↥((HS).boundary M)
  have : CompactSpace B :=
    isCompact_iff_compactSpace.mp ((HS).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨gB⟩ : Nonempty (Bundle.ContinuousRiemannianMetric E₁ (fun x : B => TangentSpace IB x)) :=
    Bundle.exists_continuousRiemannianMetric
  let : RiemannianBundle (fun x : B => TangentSpace IB x) := ⟨gB.toRiemannianMetric⟩
  let γb : κ → ℝ → B := fun k t => ⟨γ k t, hγboundary k t⟩
  have hγbs : ∀ k, ContMDiff IR IB ∞ (γb k) := fun k =>
    (isSmoothEmbedding_subtypeVal_boundary (n := 1) (k := ∞) M).contMDiff_iff_comp.2 (hγ k)
  have hγbper : ∀ k, Periodic (γb k) 1 := fun k t => Subtype.ext (hγper k t)
  -- the curves are immersed
  have hγne : ∀ k t, mfderiv IR HS (γ k) t ≠ 0 := by
    intro k t
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ (γ k t) : γ k t ∈ ⋃ i, (c i).innerSource)
    have hs := (c i).innerSource_subset_source hi
    exact curve_mfderiv_ne_zero (c i) (hc i) (γ k) (hγ k) t hs (hγpos k t i hs)
  have hinc : ContMDiff IB HS ∞ (Subtype.val : B → M) :=
    (isImmersion_subtypeVal_boundary (k := ∞) M).contMDiff
  have hγbne : ∀ k t, mfderiv IR IB (γb k) t ≠ 0 := by
    intro k t h0
    apply hγne k t
    have hcomp := mfderiv_comp t (hinc.mdifferentiableAt (x := γb k t) (by simp))
      ((hγbs k).mdifferentiableAt (x := t) (by simp))
    rw [h0, ContinuousLinearMap.comp_zero] at hcomp
    exact hcomp
  have hloc : ∀ k, IsLocalDiffeomorph IR IB ∞ (γb k) := fun k t =>
    isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) (hγbs k).contMDiffOn isOpen_univ
      (mem_univ t) BoundarylessManifold.isInteriorPoint (by simp)
      (injective_of_ne_zero _ (hγbne k t)) (by simp)
  -- the speed
  let speed : κ → ℝ → ℝ := fun k t => ‖curveVelocity IB (γb k) t‖
  have hSpeedPos : ∀ k t, 0 < speed k t := by
    intro k t
    change 0 < ‖curveVelocity IB (γb k) t‖
    rw [norm_pos_iff, curveVelocity_apply]
    intro hz
    exact hγbne k t (ContinuousLinearMap.ext_ring (hz.trans rfl))
  have hSpeedCont : ∀ k, Continuous (speed k) := by
    intro k
    have hγ₁ : ContMDiff IR IB 1 (γb k) := (hγbs k).of_le (by simp)
    have hC := (TauCeti.continuous_norm_bundle E₁ (fun x : B => TangentSpace IB x)).comp
      hγ₁.continuous_curveVelocityLift
    have hEq : (fun z : TangentBundle IB B => ‖z.snd‖) ∘ curveVelocityLift IB (γb k) =
        (fun t => ‖curveVelocity IB (γb k) t‖) := by
      funext t
      rw [Function.comp_apply, curveVelocityLift_apply]
    show Continuous (fun t => ‖curveVelocity IB (γb k) t‖)
    rw [← hEq]
    exact hC
  have hSpeedPer : ∀ k t, speed k (t + 1) = speed k t := by
    intro k t
    have hVel : (curveVelocity IB (γb k) (t + 1) : E₁) = curveVelocity IB (γb k) t :=
      (hγbper k).curveVelocity_add
    let tangent (y : B) (v : E₁) : TangentBundle IB B := TotalSpace.mk' E₁ y v
    have hLift : curveVelocityLift IB (γb k) (t + 1) = curveVelocityLift IB (γb k) t :=
      congrArg₂ tangent (hγbper k t) hVel
    exact congrArg (fun w : TangentBundle IB B => ‖w.snd‖) hLift
  -- the weight `q`
  let Q : κ → ℝ → ℝ := fun k t => dens k t / speed k t
  have hQc : ∀ k, Continuous (Q k) := fun k =>
    (hdens k).continuous.div (hSpeedCont k) (fun t => (hSpeedPos k t).ne')
  have hQpos : ∀ k t, 0 < Q k t := fun k t => div_pos (hdenspos k t) (hSpeedPos k t)
  have hQper : ∀ k t, Q k (t + 1) = Q k t := fun k t => by
    simp only [Q, hdensper, hSpeedPer]
  have hQint : ∀ k (t : ℝ) (n : ℤ), Q k (t + n) = Q k t := fun k t n => by
    have := (show Periodic (Q k) 1 from hQper k).int_mul n t
    simpa using this
  have hpre : ∀ y : B, ∃ k t, γb k t = y := fun y => by
    obtain ⟨k, t, h⟩ := hγcover y.val y.property
    exact ⟨k, t, Subtype.ext h⟩
  choose kk tt htt using hpre
  let q₀ : B → ℝ := fun y => Q (kk y) (tt y)
  have hq₀ : ∀ k t, q₀ (γb k t) = Q k t := by
    intro k t
    obtain ⟨hk, n, hn⟩ := hγinj _ _ _ _ (congrArg Subtype.val (htt (γb k t)))
    change Q (kk (γb k t)) (tt (γb k t)) = Q k t
    rw [hk]
    calc Q k (tt (γb k t)) = Q k (tt (γb k t) + n) := (hQint k _ n).symm
      _ = Q k t := by rw [← hn]
  have hq₀c : Continuous q₀ := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    have hset : q₀ ⁻¹' Z = ⋃ k, γb k '' (Icc 0 1 ∩ Q k ⁻¹' Z) := by
      ext y
      constructor
      · intro hy
        obtain ⟨k, t, rfl⟩ : ∃ k t, γb k t = y := ⟨kk y, tt y, htt y⟩
        refine mem_iUnion.mpr ⟨k, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩, ?_⟩
        · have h1 : Q k (Int.fract t) = Q k t := by
            rw [Int.fract, show t - (⌊t⌋ : ℝ) = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; ring, hQint]
          change Q k (Int.fract t) ∈ Z
          rw [h1, ← hq₀]
          exact hy
        · apply Subtype.ext
          change γ k (Int.fract t) = γ k t
          have := (show Periodic (γ k) 1 from hγper k).int_mul (-⌊t⌋) t
          rw [Int.fract, show t - (⌊t⌋ : ℝ) = t + ((-⌊t⌋ : ℤ) : ℝ) * 1 by push_cast; ring]
          exact this
      · intro hy
        obtain ⟨k, t, ⟨-, ht⟩, rfl⟩ := mem_iUnion.mp hy
        change q₀ (γb k t) ∈ Z
        rw [hq₀]
        exact ht
    rw [hset]
    exact (isCompact_iUnion fun k =>
      ((isCompact_Icc.inter_right (hZ.preimage (hQc k))).image (hγbs k).continuous)).isClosed
  let q : B → ℝ≥0 := fun y => ⟨q₀ y, by
    obtain ⟨k, t, rfl⟩ : ∃ k t, γb k t = y := ⟨kk y, tt y, htt y⟩
    rw [hq₀]
    exact (hQpos k t).le⟩
  have hqc : Continuous q := hq₀c.subtype_mk _
  have hqpos : ∀ y, 0 < q y := fun y => by
    obtain ⟨k, t, rfl⟩ : ∃ k t, γb k t = y := ⟨kk y, tt y, htt y⟩
    change (0 : ℝ) < q₀ (γb k t)
    rw [hq₀]
    exact hQpos k t
  let vol := riemannianVolume IB B
  refine ⟨vol.withDensity (fun y => (q y : ℝ≥0∞)), ?_, ?_⟩
  · intro finite e he hInj hDis hCov
    let := finite
    exact exists_circleDensity_of_weighted_riemannianVolume e he hInj hDis hCov _ q hqc hqpos rfl
  intro f
  -- the ranges of the curves partition the boundary
  have hγbc : ∀ k, Continuous (γb k) := fun k => (hγbs k).continuous
  have hRclosed : ∀ k, IsClosed (range (γb k)) := fun k => by
    have : range (γb k) = γb k '' Icc 0 1 := by
      rw [← (hγbper k).image_Icc zero_lt_one 0, zero_add]
    rw [this]
    exact (isCompact_Icc.image (hγbc k)).isClosed
  have hRdis : Pairwise (fun k k' => Disjoint (range (γb k)) (range (γb k'))) := by
    intro k k' hkk'
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact hkk' (hγinj k' k t' t (congrArg Subtype.val ht')).1.symm
  have hRcov : (⋃ k, range (γb k)) = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr ⟨kk y, tt y, htt y⟩
  -- the measure on each range
  have hspeedq : ∀ k t, ‖curveVelocity IB (γb k) t‖ₑ * (q (γb k t) : ℝ≥0∞) =
      ENNReal.ofReal (dens k t) := by
    intro k t
    have hq : ((q (γb k t) : ℝ≥0) : ℝ) = Q k t := hq₀ k t
    rw [← ofReal_norm, show (q (γb k t) : ℝ≥0∞) = ENNReal.ofReal (q (γb k t) : ℝ) from
      (ENNReal.ofReal_coe_nnreal).symm, ← ENNReal.ofReal_mul (norm_nonneg _), hq]
    congr 1
    change speed k t * (dens k t / speed k t) = dens k t
    field_simp [(hSpeedPos k t).ne']
  have hmeas_q : Measurable (fun y => (q y : ℝ≥0∞)) := hqc.measurable.coe_nnreal_ennreal
  have hγinjOn : ∀ k, InjOn (γb k) (Ioo 0 1) := by
    intro k s hs t ht hst
    obtain ⟨-, n, hn⟩ := hγinj k k s t (congrArg Subtype.val hst)
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith [hs.1, hs.2, ht.1, ht.2]
    · subst h
      simp at hn
      exact hn.symm
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith [hs.1, hs.2, ht.1, ht.2]
  have hpiece : ∀ k, (vol.withDensity (fun y => (q y : ℝ≥0∞))).restrict (range (γb k)) =
      Measure.map (γb k) (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
        (fun t => ENNReal.ofReal (dens k t))) := by
    intro k
    rw [restrict_withDensity (hRclosed k).measurableSet, ← map_speed_periodEC (hloc k) (hγbper k)
      ((hγinjOn k))]
    ext W hW
    rw [withDensity_apply _ hW, Measure.map_apply (hγbc k).measurable hW,
      withDensity_apply _ ((hγbc k).measurable hW),
      setLIntegral_map hW hmeas_q (hγbc k).measurable,
      setLIntegral_withDensity_eq_setLIntegral_mul _ _ _ ((hγbc k).measurable hW)]
    · refine setLIntegral_congr_fun ((hγbc k).measurable hW) (fun t _ => ?_)
      exact (hspeedq k t)
    · have : (fun t => ‖curveVelocity IB (γb k) t‖ₑ) = fun t => ENNReal.ofReal (speed k t) :=
        funext fun t => (ofReal_norm _).symm
      rw [this]
      exact (hSpeedCont k).measurable.ennreal_ofReal
    · exact hmeas_q.comp (hγbc k).measurable
  set μ := vol.withDensity (fun y => (q y : ℝ≥0∞)) with hμdef
  have hμsum : μ = ∑ k, μ.restrict (range (γb k)) := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hRdis
      (fun k => (hRclosed k).measurableSet), hRcov, Measure.restrict_univ]
  have hfin : ∀ k, IsFiniteMeasure (μ.restrict (range (γb k))) := by
    intro k
    rw [hpiece k]
    have : IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
        (fun t => ENNReal.ofReal (dens k t))) :=
      isFiniteMeasure_withDensity_ofReal
        (((hdens k).continuous.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
          Ioc_subset_Icc_self).hasFiniteIntegral
    infer_instance
  rw [hμsum, integral_finsetSum_measure (fun k _ => by
    have := hfin k
    exact (BoundedContinuousFunction.mkOfCompact f).integrable _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpiece k, integral_map (hγbc k).aemeasurable f.continuous.aestronglyMeasurable]
  change ∫ t, f (γb k t) ∂(((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
    (fun t => ((Real.toNNReal (dens k t) : ℝ≥0) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (hdens k).continuous.measurable.real_toNNReal,
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (Real.toNNReal (dens k t)) • f (γb k t) = f (γb k t) * dens k t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hdenspos k t).le, smul_eq_mul, mul_comm]

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.boundaryMeasure17
