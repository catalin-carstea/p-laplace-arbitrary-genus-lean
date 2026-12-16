import WolffEnlargedModulationOrientation
import WolffIntrinsicAdaptedOrientation
import WolffMaximalChartRead
import WolffDevelopingAreaComparison

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M P ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]

/-- The same intrinsic adapted phase works on the whole closed carrier.
Its orientation, slab and area comparison are uniform in wavelength. -/
theorem Data.enlargedSublevel_wolffPhaseControl
    (d : Data M) {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hCompact : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ x, Injective (mfderiv IA IA κ x))
    (a : d.Space → P) (ha : ContMDiff IA 𝓘(ℝ,P) ∞ a)
    (b θ : ℝ × P → ℝ) (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
    letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    let κS := κ ∘ j
    ∀ [MeasurableSpace S] [BorelSpace S]
      (c : ι → RelativelyCompactSurfaceChart S)
      (_ : ∀ i, (c i).chart ∈ atlas H S)
      (_ : ∀ i q, q ∈ (c i).domain →
        0 < (euclideanJacobian (fderiv ℝ (κS ∘ (c i).coordinates.symm) q)).det)
      (ρ : SmoothPartitionOfUnity ι HS S univ),
      ∃ ε T L B : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ T ∧ 0 < L ∧ 0 < B ∧
        ∀ h ∈ Ioc (0 : ℝ) ε,
          let Φ := globalModulatedDeveloping hp h κS (fun x : S => b (h,a x.val))
            (fun x : S => θ (h,a x.val))
          ContMDiff HS IA ∞ Φ ∧ (∀ x, Injective (mfderiv HS IA Φ x)) ∧
          (∀ x, L ≤ (intrinsicAdaptedJacobian κS Φ x).det) ∧
          (∀ x, |Φ x 0| ≤ T) ∧
          (∀ i q, q ∈ (c i).domain →
            0 < (euclideanJacobian (fderiv ℝ (Φ ∘ (c i).coordinates.symm) q)).det) ∧
          surfaceDevelopingAreaMeasure c Φ ρ ≤
            ENNReal.ofReal B • surfaceDevelopingAreaMeasure c κS ρ ∧
          surfaceDevelopingAreaMeasure c κS ρ ≤
            ENNReal.ofReal L⁻¹ • surfaceDevelopingAreaMeasure c Φ ρ := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  let smooth : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
  let : IsManifold HS ∞ S := smooth
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  let κS := κ ∘ j
  let bU (z : ℝ × U) := b (z.1,a z.2.val)
  let θU (z : ℝ × U) := θ (z.1,a z.2.val)
  have haU : ContMDiff IA 𝓘(ℝ,P) ∞ (a ∘ (Subtype.val : U → d.Space)) :=
    ha.comp contMDiff_subtype_val
  have hbU : ContMDiff ((IR).prod IA) IR ∞ bU :=
    hb.contMDiff.comp (contMDiff_fst.prodMk_space (haU.comp contMDiff_snd))
  have hθU : ContMDiff ((IR).prod IA) IR ∞ θU :=
    hθ.contMDiff.comp (contMDiff_fst.prodMk_space (haU.comp contMDiff_snd))
  obtain ⟨hj,hκS,_⟩ := d.enlargedSublevel_restrict_immersion hδ U hU κ hκ hImm
  obtain ⟨r,L₀,_,hr,hL₀,_,hIntrinsic⟩ := d.enlargedSublevel_intrinsicAdaptedOrientation
    hδ hp U hU hCompact κ hκ hImm bU θU hbU hθU
  obtain ⟨s,L₁,B,hs,hL₁,hB,hLocal⟩ := d.enlargedSublevel_globalModulatedDeveloping_orientation
    hp U hU hCompact κ hκ hImm bU θU hbU hθU
  let : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  let bS (z : ℝ × S) := bU (z.1,j z.2)
  let θS (z : ℝ × S) := θU (z.1,j z.2)
  have hbS : Continuous bS := hbU.continuous.comp (continuous_fst.prodMk (hj.continuous.comp continuous_snd))
  obtain ⟨T,hT,hSlab⟩ := exists_globalModulatedDeveloping_slab hp κS bS θS
    (K := univ) isCompact_univ hκS.continuous.continuousOn hbS.continuousOn
  let ε := min 1 (min r s)
  let L := min L₀ L₁
  have hε : 0 < ε := lt_min zero_lt_one (lt_min hr hs)
  have hL : 0 < L := lt_min hL₀ hL₁
  have hMax : letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
      IsManifold HS ∞ S := surfaceMaximalChartedSpace_isManifold
  let csM : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
  let : ChartedSpace H S := csM
  let : IsManifold HS ∞ S := hMax
  dsimp only
  intro _ _ c hc hdet ρ
  refine ⟨ε,T,L,B,hε,min_le_left ..,hT,hL,hB,fun h hh => ?_⟩
  have hhr : h ∈ Ioc (0 : ℝ) r := ⟨hh.1,hh.2.trans ((min_le_right ..).trans (min_le_left ..))⟩
  have hhs : h ∈ Ioc (0 : ℝ) s := ⟨hh.1,hh.2.trans ((min_le_right ..).trans (min_le_right ..))⟩
  let Φ := globalModulatedDeveloping hp h κS (bS.curry h) (θS.curry h)
  obtain ⟨hΦ,hΦI,hQ⟩ := hIntrinsic h hhr
  have hΦM : ContMDiff HS IA ∞ Φ :=
    contMDiff_surfaceMaximalChartedSpace (cs := cs) Φ hΦ
  have hκM : ContMDiff HS IA ∞ κS :=
    contMDiff_surfaceMaximalChartedSpace (cs := cs) κS hκS
  have hΦIM (x : S) : Injective (mfderiv HS IA Φ x) := by
    rw [mfderiv_surfaceMaximalChartedSpace (cs := cs) Φ x]
    exact hΦI x
  have hQM (x : S) : L ≤ (intrinsicAdaptedJacobian κS Φ x).det := by
    rw [intrinsicAdaptedJacobian_surfaceMaximalChartedSpace (cs := cs) κS Φ x]
    exact (min_le_left ..).trans (hQ x).1
  have hCharts (i : ι) (q : E) (hq : q ∈ (c i).domain) := by
    have hcq : ContinuousAt (c i).coordinates.symm q :=
      (referenceInteriorBranch (c i) (hc i)).continuousOn_invFun.continuousAt
        ((c i).domain.isOpen.mem_nhds hq)
    have hDiff : DifferentiableAt ℝ (κS ∘ (c i).coordinates.symm) q :=
      (((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hκM i).mono
        ((c i).domain_subset_coordinateClosure (hc i))).contDiffAt
          ((c i).domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
    refine hLocal h hhs (c i).coordinates.symm q hcq hDiff ?_
    simpa only [euclideanJacobian,LinearMap.det_toMatrix,ContinuousLinearMap.det] using hdet i q hq
  have hMeasure := surfaceDevelopingAreaMeasure_compare_of_local_comp c hc ρ κS Φ hκM hΦM hL hB.le
    (fun i q hq => by
      obtain ⟨F,hR,hF,hLq,hBq⟩ := (hCharts i q hq).1
      exact ⟨F,hF,hR,(min_le_right ..).trans hLq,hBq⟩)
  exact ⟨hΦM,hΦIM,hQM,fun x => hSlab h ⟨hh.1.le,hh.2.trans (min_le_left ..)⟩ x (mem_univ x),
    fun i q hq => (hCharts i q hq).2,hMeasure⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_wolffPhaseControl
