import SurfaceInverseSplitDN
import BoundaryMeasureIdentity
import SurfaceInverseBoundaryWeight
import HolomorphicTraceEnergy
import SurfaceChartFluxProduct

/-!
# Bridge from premise B5b (DN form) to Lemma 11

From the hypotheses of `FixedConformalFactorPremiseDN` we build the data used by
`boundaryMeasureIdentity_of_weak`:

* `exists_conformalScale` : for a smooth density `C`, a global smooth positive
  `s = (det C)^{1/4}`, i.e. `s² = √det C` in every closed chart core. The weight
  `√det C` is chart independent for positive transitions
  (`exists_surfaceDensityWeight`); it extends from the open half balls to the closed
  cores by continuity.
* `isScalarMultiple_normalized` : `C = s² · normalizedDensity C`.
* `exists_fixedFactorData` : the common `N = normalizedDensity C₁`, smooth, with
  `C₁ = s₁² N`, `C₂ = s₂² N` (equality of normalized densities extended from interior
  points by continuity), and `s₁ = s₂` on `∂M` from
  `boundary_weight_eq_of_sameWeakLinearDN` (every boundary point lies in an inner
  boundary window by the covering hypothesis).
* `boundaryMeasureIdentity_of_premise` : Lemma 11 under the hypotheses of
  `FixedConformalFactorPremiseDN`.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem fb_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem fb_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a fb_two_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) fb_one_lt_two fb_two_ne_top

include hc in
/-- Two chart readings continuous on a closed core and equal on the open half ball
agree on the closed core. -/
theorem eqOn_coordinateClosure_of_domain {β : Type*} [TopologicalSpace β] [T2Space β]
    (k : ι) {f g : ChartPlane → β} (hf : ContinuousOn f (c k).coordinateClosure)
    (hg : ContinuousOn g (c k).coordinateClosure) (h : EqOn f g (c k).domain) :
    EqOn f g (c k).coordinateClosure :=
  h.of_subset_closure hf hg ((c k).domain_subset_coordinateClosure (hc k))
    ((c k).coordinateClosure_eq_closure_domain (hc k)).le

/-- The relative ball of a trimmed chart lies in its closed core. -/
theorem ball_inter_range_subset_coordinateClosure (k : ι) :
    ball (c k).center.val (c k).radius ∩ range (𝓡∂ 2) ⊆ (c k).coordinateClosure := by
  rintro q ⟨hq, z, rfl⟩
  have hz : z ∈ (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      ball (c k).center.val (c k).radius := hq
  have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
  refine ⟨(c k).chart.symm z, subset_closure (mem_image_of_mem _ hz), ?_⟩
  change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) = (𝓡∂ 2) z
  rw [(c k).chart.right_inv hzt]

include hc horient in
/-- **Global conformal scale.** A smooth density `C` has a global smooth positive
`s` with `s² = √det C` (so `s⁴ = det C`) at every point of every closed chart core. -/
theorem exists_conformalScale (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) :
    ∃ s : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s ∧ (∀ x, 0 < s x) ∧
      ∀ k, ∀ q ∈ (c k).coordinateClosure,
        s ((c k).coordinates.symm q) ^ 2 = Real.sqrt (C.coeff k q).det := by
  obtain ⟨σ, hσc, hσpos, hσ⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  have hσK : ∀ k, ∀ q ∈ (c k).coordinateClosure,
      σ ((c k).coordinates.symm q) = Real.sqrt (C.coeff k q).det := fun k =>
    eqOn_coordinateClosure_of_domain hc k
      (hσc.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse)
      (hC.sqrtDet_contDiffOn k).continuousOn (fun q hq => hσ k q hq)
  refine ⟨fun x => Real.sqrt (σ x), ?_, fun x => Real.sqrt_pos.2 (hσpos x), fun k q hq => ?_⟩
  · refine contMDiff_of_chartReadings hc hcover fun i x hx => ?_
    let g : ChartPlane → ℝ := fun q => Real.sqrt (Real.sqrt (C.coeff i q).det)
    have hg : ContDiffOn ℝ ∞ g (c i).coordinateClosure :=
      (hC.sqrtDet_contDiffOn i).sqrt fun q hq =>
        (Real.sqrt_pos.2 (C.posDef i q hq).det_pos).ne'
    have hxs : x ∈ (c i).source := (c i).innerSource_subset_source hx
    have hp : (c i).coordinates x ∈ (c i).coordinateClosure :=
      mem_image_of_mem _ (subset_closure hxs)
    have hpb : (c i).coordinates x ∈ ball (c i).center.val (c i).radius := by
      have h := ((c i).mem_innerSource_iff.mp hx).2
      exact lt_of_lt_of_le h (half_le_self (c i).radius_pos.le)
    have hnhd : (c i).coordinateClosure ∈ 𝓝[range (𝓡∂ 2)] (c i).coordinates x :=
      mem_nhdsWithin.2 ⟨_, isOpen_ball, hpb, ball_inter_range_subset_coordinateClosure i⟩
    refine ((hg _ hp).mono_of_mem_nhdsWithin hnhd).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with q hq
      simp only [Function.comp_apply, g, hσK i q hq]
    · simp only [Function.comp_apply, g, hσK i _ hp]
  · rw [Real.sq_sqrt (hσpos _).le, hσK k q hq]

/-- `C = s² · normalizedDensity C` on the closed cores when `s² = √det C`. -/
theorem isScalarMultiple_normalized (C : SurfaceConductivityDensity c) {s : M → ℝ}
    (hs : ∀ k, ∀ q ∈ (c k).coordinateClosure,
      s ((c k).coordinates.symm q) ^ 2 = Real.sqrt (C.coeff k q).det) (k : ι)
    {q : ChartPlane} (hq : q ∈ (c k).coordinateClosure) :
    C.coeff k q = s ((c k).coordinates.symm q) ^ 2 • normalizedDensity (C.coeff k q) := by
  rw [hs k q hq]
  exact (C.splitting k hq).2.1

/-- `s² = √det C` gives `s⁴ = det C`. -/
theorem scale_pow_four {C : SurfaceConductivityDensity c} {s : M → ℝ}
    (hs : ∀ k, ∀ q ∈ (c k).coordinateClosure,
      s ((c k).coordinates.symm q) ^ 2 = Real.sqrt (C.coeff k q).det) (k : ι)
    {q : ChartPlane} (hq : q ∈ (c k).coordinateClosure) :
    s ((c k).coordinates.symm q) ^ 4 = (C.coeff k q).det := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs k q hq, Real.sq_sqrt (C.posDef k q hq).det_pos.le]

include hc horient in
/-- **Bridge.** Under the hypotheses of `FixedConformalFactorPremiseDN`, the two densities
are `Cⱼ = sⱼ² N` with the common smooth `N = normalizedDensity C₁`, global smooth positive
`sⱼ = (det Cⱼ)^{1/4}`, and `s₁ = s₂` on the boundary. -/
theorem exists_fixedFactorData [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (hnorm : ∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) :
    ∃ (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ), N.IsSmooth c ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂ ∧
      (∀ x, 0 < s₁ x) ∧ (∀ x, 0 < s₂ x) ∧
      (∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x) ∧
      C₁.IsScalarMultiple N s₁ ∧ C₂.IsScalarMultiple N s₂ ∧
      (∀ k, ∀ q ∈ (c k).coordinateClosure,
        N.coeff k q = normalizedDensity (C₁.coeff k q) ∧ (N.coeff k q).det = 1) ∧
      (∀ k, ∀ q ∈ (c k).coordinateClosure,
        s₁ ((c k).coordinates.symm q) ^ 4 = (C₁.coeff k q).det ∧
        s₂ ((c k).coordinates.symm q) ^ 4 = (C₂.coeff k q).det) := by
  have hDN' := hDN
  obtain ⟨ρ, hρ, -⟩ := hDN'
  obtain ⟨s₁, hs₁, hs₁pos, hs₁K⟩ := exists_conformalScale hc horient hcover ρ hρ C₁ h₁
  obtain ⟨s₂, hs₂, hs₂pos, hs₂K⟩ := exists_conformalScale hc horient hcover ρ hρ C₂ h₂
  let N := C₁.normalized h₁ hc horient
  have hNK : ∀ k, ∀ q ∈ (c k).coordinateClosure,
      normalizedDensity (C₁.coeff k q) = normalizedDensity (C₂.coeff k q) := by
    intro k
    refine eqOn_coordinateClosure_of_domain hc k ((C₁.normalized h₁ hc horient).continuousOn k)
      ((C₂.normalized h₂ hc horient).continuousOn k) ?_
    intro q hq
    rw [← (c k).coordinates_image_source_interior (hc k)] at hq
    obtain ⟨x, ⟨hx, hint⟩, rfl⟩ := hq
    exact hnorm k x hx hint
  refine ⟨N, s₁, s₂, SurfaceConductivityDensity.normalized_isSmooth hc horient C₁ h₁,
    hs₁, hs₂, hs₁pos, hs₂pos, ?_, fun k q hq => isScalarMultiple_normalized C₁ hs₁K k hq,
    fun k q hq => ?_, fun k q hq => ⟨rfl, C₁.normalized_det hc horient h₁ k q hq⟩,
    fun k q hq => ⟨scale_pow_four hs₁K k hq, scale_pow_four hs₂K k hq⟩⟩
  · intro x hx
    have hxc : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxc
    have hxi := ((c i).mem_innerSource_iff.mp hi).1
    have hxs : x ∈ (c i).source := (c i).innerSource_subset_source hi
    have h0 := (surfaceBoundaryPoint_iff_chart_zero (hc i) hxi).mp hx
    have hyx : surfaceBoundaryModelPoint (((c i).chart x).val 1) = (c i).chart x :=
      surfaceBoundaryModelPoint_tangent h0
    have hy : ((c i).chart x).val 1 ∈ (c i).innerBoundaryWindow := ⟨x, hi, hyx.symm⟩
    have W := boundary_weight_eq_of_sameWeakLinearDN hc horient C₁ C₂ hDN i hy
    have hq : chartProductCoordinates.symm (0, ((c i).chart x).val 1) = (c i).coordinates x := by
      rw [SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]
      exact congrArg Subtype.val hyx
    rw [hq] at W
    have hp : (c i).coordinates x ∈ (c i).coordinateClosure :=
      mem_image_of_mem _ (subset_closure hxs)
    have e₁ := hs₁K i _ hp
    have e₂ := hs₂K i _ hp
    rw [coordinates_symm_coordinates hxs] at e₁ e₂
    exact (pow_left_inj₀ (hs₁pos x).le (hs₂pos x).le two_ne_zero).1 (by rw [e₁, e₂, W])
  · rw [isScalarMultiple_normalized C₂ hs₂K k hq, ← hNK k q hq]
    rfl

section Main

variable [CompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 1600000 in
include hc horient in
/-- **Lemma 11 under the hypotheses of `FixedConformalFactorPremiseDN`.** Two smooth
densities with the same weak DN map and equal normalized densities at interior chart
points have a common smooth `N` and global smooth positive `sⱼ = (det Cⱼ)^{1/4}` with
`Cⱼ = sⱼ² N` and `s₁ = s₂` on `∂M`; for these, every pair of weak solutions with smooth
boundary data satisfies the boundary-measure identity of Lemma 11. -/
theorem boundaryMeasureIdentity_of_premise
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (hnorm : ∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) :
    ∃ (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ), N.IsSmooth c ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂ ∧
      (∀ x, 0 < s₁ x) ∧ (∀ x, 0 < s₂ x) ∧
      (∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x) ∧
      C₁.IsScalarMultiple N s₁ ∧ C₂.IsScalarMultiple N s₂ ∧
      (∀ k, ∀ q ∈ (c k).coordinateClosure,
        N.coeff k q = normalizedDensity (C₁.coeff k q) ∧ (N.coeff k q).det = 1) ∧
      (∀ k, ∀ q ∈ (c k).coordinateClosure,
        s₁ ((c k).coordinates.symm q) ^ 4 = (C₁.coeff k q).det ∧
        s₂ ((c k).coordinates.symm q) ^ 4 = (C₂.coeff k q).det) ∧
      ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
        (_ : ρ.IsSubordinate (fun i => (c i).source))
        {f₁ f₂ : M → ℝ} (_ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₁)
        (_ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₂) (φ₁ φ₂ : V)
        (_ : ∀ i, (W1p.value (φ₁.1 i) : ChartPlane → ℝ)
          =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] f₁ ∘ (c i).coordinates.symm)
        (_ : ∀ i, (W1p.value (φ₂.1 i) : ChartPlane → ℝ)
          =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] f₂ ∘ (c i).coordinates.symm)
        (v₁' v₂' : V) (_ : T v₁' = T φ₁) (_ : T v₂' = T φ₂)
        (_ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₁ ρ v₁'.val w.val = 0)
        (_ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₂ ρ v₂'.val w.val = 0),
      ∃ v₁ v₂ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂ ∧
        (∀ i, (W1p.value (v₁'.1 i) : ChartPlane → ℝ)
          =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₁ ∘ (c i).coordinates.symm) ∧
        (∀ i, (W1p.value (v₂'.1 i) : ChartPlane → ℝ)
          =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₂ ∘ (c i).coordinates.symm) ∧
        ∀ {u₁ u₂ : M → ℝ}, (∀ x, u₁ x = s₁ x * v₁ x) → (∀ x, u₂ x = s₂ x * v₂ x) →
        (∑ k, ∫ q in ((c k).domain : Set ChartPlane),
            ρ k ((c k).coordinates.symm q) *
              ((chartPotential N s₁ k q - chartPotential N s₂ k q) *
                u₁ ((c k).coordinates.symm q) * u₂ ((c k).coordinates.symm q))) =
          -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈
              ball (c k).center.val (c k).radius},
            ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
              (u₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
                u₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) /
                s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
                ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                    surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
                  (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                    surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0)) := by
  obtain ⟨N, s₁, s₂, hN, hs₁, hs₂, hs₁pos, hs₂pos, hs₀, hC₁, hC₂, hNdef, hpow⟩ :=
    exists_fixedFactorData hc horient hcover C₁ C₂ h₁ h₂ hDN hnorm
  refine ⟨N, s₁, s₂, hN, hs₁, hs₂, hs₁pos, hs₂pos, hs₀, hC₁, hC₂, hNdef, hpow, ?_⟩
  intro ρ hρ f₁ f₂ hf₁ hf₂ φ₁ φ₂ hφ₁ hφ₂ v₁' v₂' htrace₁ htrace₂ hweak₁ hweak₂
  exact boundaryMeasureIdentity_of_weak hc horient hcover root hroot N hN hs₁ hs₂ hs₁pos hs₂pos
    hs₀ hC₁ hC₂ hDN ρ hρ hf₁ hf₂ φ₁ φ₂ hφ₁ hφ₂ v₁' v₂' htrace₁ htrace₂ hweak₁ hweak₂

end Main

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_conformalScale
#print axioms PLaplaceGenus.exists_fixedFactorData
#print axioms PLaplaceGenus.boundaryMeasureIdentity_of_premise
