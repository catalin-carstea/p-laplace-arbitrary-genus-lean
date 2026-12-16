import AtlasSubquadraticAdmissibility
import AtlasSubquadraticFixed
import AtlasSubquadraticMovingBounds
import BregmanTraceQuotient
import SurfaceGradientCoercivity
import SubquadraticWeakAdmissible
import SurfaceExponentUpgrade
import SurfaceReducedResponse

open Filter Matrix MeasureTheory NormedSpace Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff Topology BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hp₂.ne_top
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a ENNReal.ofNat_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient hp hp₂.ne_top
local notation "T₂" => surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) ENNReal.ofNat_ne_top

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a subquadratic surface weak solution with bounded metric gradient,
the reduced second variation in a direction with an admissible quadratic
lift is the infimum of the singular conductivity energy in that trace fiber. -/
theorem exists_surfaceSubquadraticSecondVariation
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : Vp) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
      Real.sqrt (lengthSq (g.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x))) ≤ R)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : Vp, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0)
    (z₀ : V₂) :
    let _ : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
      fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
    let J := (a).compatibleExponent (p := p) (q := 2) hp₂.ne_top ENNReal.ofNat_ne_top hp₂.le
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let Q (z : V₂) (i : ι) (x : ChartPlane) := part.weighted i x *
      (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (part.metric i x)
        (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x))
    let A : Set V₂ := {z | T₂ z = T₂ z₀ ∧
      (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0) ∧
      (∀ i, Integrable (Q z i) ((a).chartMeasure i))}
    let E := surfaceReducedEnergy hp hp₂.ne_top c hc horient g σ ρ hρ
    let k := T (J z₀)
    z₀ ∈ A → ∃ q : ℝ, IsGLB ((fun z => ∑ i, ∫ x, Q z i x ∂(a).chartMeasure i) '' A) q ∧
      Tendsto (traceBregmanQuotient E (fderiv ℝ E (T u)).toLinearMap (T u) k) (𝓝[≠] 0) (𝓝 q) ∧
      Tendsto (symmetricSecondQuotient E (T u) k) (𝓝[≠] 0) (𝓝 q) := by
  intro hfinMeas J part Q A E k hz₀
  let hpTop : p ≠ ⊤ := hp₂.ne_top
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpos := ENNReal.toReal_pos hp₀ hpTop
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  let bulk (v : Vp) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
    part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.1 i) x
  let L := (fderiv ℝ E (T u)).toLinearMap
  let F := traceBregmanQuotient E L (T u) k
  let qEnergy (z : V₂) := ∑ i, ∫ x, Q z i x ∂(a).chartMeasure i
  obtain ⟨lift, hTlift, hlift, hmin, hder, _, _⟩ :=
    surfaceReducedEnergy_spec hp hpTop c hc horient hinner root hroot g σ hσ hσpos ρ hρ
  have hlift' (f : BoundaryTraceSpace (p := p) c hc) : E f = bulk (lift f) := hlift f
  have hle (w : Vp) : E (T w) ≤ bulk w := (hlift (T w)).trans_le (hmin (T w) w rfl)
  have hu := (surfaceTrace_minimal_iff_weak hp hpTop c hc horient g σ hσ hσpos ρ hρ u).mpr hweak
  have huE : bulk u = E (T u) := le_antisymm
    ((hu (lift (T u)) (hTlift (T u))).trans_eq (hlift (T u)).symm) (hle u)
  have hL (w : Vp) : L (T w) = (a).metricFluxIntegral part.metric part.weighted u.1 w.1 :=
    surfaceReducedEnergy_fderiv_eq_flux_of_weak hp hpTop c hc horient hinner root hroot
      g σ hσ hσpos ρ hρ u w hweak
  obtain ⟨fields, hG, hw, hFields⟩ := exists_surfaceGradientFields_ae c hc horient p.toReal
    hpos g σ hσ (fun x => (hσpos x).le) ρ hρ
  obtain ⟨quadraticFields, _, _, hQuadFields⟩ := exists_surfaceGradientFields_ae c hc horient 2
    zero_lt_two g σ hσ (fun x => (hσpos x).le) ρ hρ
  let D : Vp →L[ℝ] ∀ i, (a).ChartLp p i :=
    ((a).transformedGradient fields).comp ((a).compatibleSubmodule hpTop).subtypeL
  have hfield (w : Vp) : (a).fieldEnergy fields w.1 = bulk w := by
    rw [(a).fieldEnergy_eq_metricEnergy hp₀ hpTop fields w.1 part.metric part.weighted hG hw hFields]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_div_assoc _ _ _)
  have hB (w : Vp) (t : ℝ) : finiteScaledBregman (a).chartMeasure (D u) (D w) t =
      2 / t ^ 2 * (bulk (u + t • w) - bulk u - t * L (T w)) := by
    have h := (a).finiteScaledBregman_eq_fieldEnergy hp hpTop fields u.1 w.1 t
    dsimp only at h
    rw [(a).fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields part.metric part.weighted
      hG hw hFields, ← hL w] at h
    change _ = 2 / t ^ 2 * ((a).fieldEnergy fields (u + t • w).1 -
      (a).fieldEnergy fields u.1 - t * L (T w)) at h
    rwa [hfield, hfield] at h
  let w (t : ℝ) := t⁻¹ • (lift (T u + t • k) - u)
  have hwTrace {t : ℝ} (ht : t ≠ 0) : T (w t) = k := by
    dsimp [w]
    rw [map_smul, map_sub, hTlift, add_sub_cancel_left, inv_smul_smul₀ ht]
  have hwLift {t : ℝ} (ht : t ≠ 0) : u + t • w t = lift (T u + t • k) := by
    dsimp [w]
    rw [smul_inv_smul₀ ht]
    abel
  have hwEq {t : ℝ} (ht : t ≠ 0) : finiteScaledBregman (a).chartMeasure (D u) (D (w t)) t = F t := by
    rw [hB, hwLift ht, huE, hwTrace ht, ← hlift']
    rfl
  have htrial (v : Vp) (hv : T v = k) (t : ℝ) :
      F t ≤ finiteScaledBregman (a).chartMeasure (D u) (D v) t := by
    rw [hB, huE, hv]
    unfold F traceBregmanQuotient
    have ht' : T (u + t • v) = T u + t • k := by rw [map_add, map_smul, hv]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (sub_le_sub_right (ht' ▸ hle (u + t • v)) _) _) (by positivity)
  have hQmatch (z : V₂) (i : ι) :
      (fun x => WithLp.ofLp (D (J z) i x) ⬝ᵥ conductivity p.toReal 1
        (WithLp.ofLp (D u i x)) *ᵥ WithLp.ofLp (D (J z) i x)) =ᵐ[(a).chartMeasure i] Q z i := by
    apply ((a).fieldConductivityDensity_ae_eq_metric hp hpTop (ne_of_lt hp₂R) fields part.metric
      part.weighted hG hw hFields u.1 (J z).1 i).trans
    filter_upwards [(a).compatibleExponent_gradient hpTop ENNReal.ofNat_ne_top hp₂.le z i] with x hx
    simp only [Q, show W1p.gradient ((J z).1 i) x = _ from hx]
  have hupper (z : V₂) (hz : z ∈ A) {d : ℝ} (hd : qEnergy z < d) :
      ∀ᶠ t in 𝓝[≠] 0, F t < d := by
    have hzT₂ : T₂ z = T₂ z₀ := hz.1
    have hzT₂' : T₂ (z - z₀) = 0 := by rw [map_sub, hzT₂, sub_self]
    have hzT : T (J (z - z₀)) = 0 :=
      compatibleExponent_zeroTrace c hc horient hinner (p := p) (q := 2) hp
        (by norm_num) hpTop ENNReal.ofNat_ne_top hp₂.le (z - z₀) hzT₂'
    have hztrace : T (J z) = k := by rwa [map_sub, map_sub, sub_eq_zero] at hzT
    have hcrit (i : ι) : ∀ᵐ x ∂(a).chartMeasure i,
        W1p.gradient (u.1 i) x = 0 → W1p.gradient ((J z).1 i) x = 0 := by
      filter_upwards [(a).compatibleExponent_gradient hpTop ENNReal.ofNat_ne_top hp₂.le z i,
        hz.2.1 i] with x hx hzx hu₀
      exact hx.trans (hzx hu₀)
    have hdzero := (a).transformed_gradient_zero_of_raw_gradient_zero hp hpTop fields part.metric
      part.weighted hG hw hFields u.1 (J z).1 hcrit
    have hfix : Tendsto (finiteScaledBregman (a).chartMeasure (D u) (D (J z))) (𝓝[≠] 0)
        (𝓝 (qEnergy z)) := by
      have hq : (∑ i, ∫ x, WithLp.ofLp (D (J z) i x) ⬝ᵥ conductivity p.toReal 1
          (WithLp.ofLp (D u i x)) *ᵥ WithLp.ofLp (D (J z) i x) ∂(a).chartMeasure i) =
            qEnergy z := Finset.sum_congr rfl fun i _ => integral_congr_ae (hQmatch z i)
      rw [← hq]
      unfold finiteScaledBregman
      apply tendsto_finsetSum Finset.univ
      intro i _
      exact tendsto_integral_scaledBregman_subquadratic hp hp₂ (D u i) (D (J z) i)
        (hdzero i) ((hz.2.2 i).congr (hQmatch z i).symm)
    exact (hfix.eventually (Iio_mem_nhds hd)).mono fun t ht => (htrial (J z) hztrace t).trans_lt ht
  have hq₀ (z : V₂) : 0 ≤ qEnergy z := by
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg_of_ae
    filter_upwards [hG i, hw i] with x hGx hwx
    apply mul_nonneg hwx
    by_cases hu₀ : WithLp.ofLp (W1p.gradient (u.1 i) x) = 0
    · rw [hu₀, conductivity_zero_of_exponent_ne_two (ne_of_lt hp₂R), Matrix.zero_mulVec, dotProduct_zero]
    · exact (conductivity_posDef hpR hGx hu₀).posSemidef.dotProduct_mulVec_nonneg _
  obtain ⟨K, hK, hKpos, hKmem⟩ :=
    compact_surface_coefficients c hc g.coeff g.continuousOn g.posDef σ hσ hσpos
  have hcoeff (i : ι) : ∀ᵐ x ∂(a).chartMeasure i, (part.original i x, part.metric i x) ∈ K := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact hKmem i x hx
  obtain ⟨C, hCoerc⟩ :=
    exists_surface_transformedGradient_zeroTrace_bound hc horient hp hpTop hinner root hroot
      part fields hK hKpos hcoeff hw hFields
  have hRef := surface_traceKer_reflexive_of_transformedGradient_bound hc horient hp hpTop fields hCoerc
  let M₀ := max (qEnergy z₀ + 1) 0
  have hM₀ : ∀ᶠ t in 𝓝[≠] 0, F t ≤ M₀ :=
    (hupper z₀ hz₀ (lt_add_one _)).mono fun t ht => ht.le.trans (le_max_left _ _)
  let N := max (E (T u) + 1) 0
  have hN : ∀ᶠ t in 𝓝[≠] (0 : ℝ), E (T u + t • k) ≤ N := by
    have hct : Continuous (fun t : ℝ => T u + t • k) := by fun_prop
    have hlim : Tendsto (fun t : ℝ => E (T u + t • k)) (𝓝[≠] 0) (𝓝 (E (T u))) := by
      have h := (hct.tendsto 0).mono_left
        (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      exact (hder _).continuousAt.tendsto.comp (by simpa only [zero_smul, add_zero] using h)
    exact (hlim.eventually (Iio_mem_nhds (lt_add_one _))).mono fun t ht =>
      ht.le.trans (le_max_left _ _)
  have hpuncture : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨⟨B, _, hBnd⟩, hzeroLim⟩ := (a).fieldEnergy_subquadratic_moving_bounds hp hp₂ fields u.1
    (fun t => (w t).1) (M := M₀) (N := N) (le_max_right _ _) (le_max_right _ _) (by
      filter_upwards [hM₀, hN, hpuncture] with t ht hn ht₀
      constructor
      · rw [← (a).finiteScaledBregman_eq_fieldEnergy hp hpTop fields u.1 (w t).1 t]
        change finiteScaledBregman (a).chartMeasure (D u) (D (w t)) t ≤ M₀
        exact (hwEq ht₀).trans_le ht
      · change (a).fieldEnergy fields (u + t • w t).1 ≤ N
        rw [hwLift ht₀, hfield, ← hlift']
        exact hn)
  let S := qEnergy '' A
  have hSne : S.Nonempty := ⟨qEnergy z₀, z₀, hz₀, rfl⟩
  have hSbd : BddBelow S := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hq₀ z⟩
  let q := sInf S
  have hglb : IsGLB S q := isGLB_csInf hSne hSbd
  have hF : Tendsto F (𝓝[≠] 0) (𝓝 q) := by
    apply tendsto_order.2
    constructor
    · intro d hd
      by_contra hfail
      have hbad : ∃ᶠ t in 𝓝[≠] (0 : ℝ), F t ≤ d := by
        simpa only [Filter.Frequently, not_le] using hfail
      let l := 𝓝[≠] (0 : ℝ) ⊓ 𝓟 {t | F t ≤ d}
      let : NeBot l := frequently_iff_neBot.mp hbad
      have hl : l ≤ 𝓝[≠] (0 : ℝ) := inf_le_left
      have hcap : ∀ᶠ t in l, finiteScaledBregman (a).chartMeasure (D u) (D (w t)) t ≤ d := by
        filter_upwards [(eventually_mem_principal {t | F t ≤ d}).filter_mono
          (show l ≤ 𝓟 {t | F t ≤ d} from inf_le_right), hpuncture.filter_mono hl] with t ht ht₀
        rwa [hwEq ht₀]
      have hTrace : ∀ᶠ t in l, T (w t) = T (J z₀) :=
        (hpuncture.filter_mono hl).mono fun _ ht => hwTrace ht
      have hid : Tendsto (id : ℝ → ℝ) l (𝓝[≠] 0) := tendsto_id.mono_left hl
      obtain ⟨v, hvT, hv0, hInt, hSum⟩ := exists_subquadratic_weak_admissible (a).chartMeasure
        hp hp₂ T D hRef hCoerc u (J z₀) w id hid hTrace (hBnd.filter_mono hl) hcap
        (fun i => (hzeroLim i).mono_left hl)
      have hg := (a).memLp_two_gradient_of_subquadratic_conductivity hp hpTop hp₂R
        part fields quadraticFields hK hKpos hcoeff hw hFields hQuadFields u v hR hbound hv0 hInt
      obtain ⟨z, hzv, hzT⟩ := exists_compatibleExponent_two_eq_of_memLp_gradient_in_fiber
        c hc horient hp hp₂ hinner v z₀ hvT hg
      have hRaw := (a).raw_gradient_zero_of_transformed_gradient_zero hpTop part fields
        (fun i => (hcoeff i).mono fun _ hx => (hKpos _ hx).1) hG hw hFields u v hv0
      have hz0 (i : ι) : ∀ᵐ x ∂(a).chartMeasure i,
          W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0 := by
        have hx := (a).compatibleExponent_gradient hpTop ENNReal.ofNat_ne_top hp₂.le z i
        change W1p.gradient ((J z).1 i) =ᵐ[(a).chartMeasure i] _ at hx
        rw [hzv] at hx
        filter_upwards [hRaw i, hx] with x hraw hgrad hu₀
        exact hgrad.symm.trans (hraw hu₀)
      have hmatch (i : ι) := hQmatch z i
      have hzv' : J z = v := hzv
      have hmatch' (i : ι) : (fun x => WithLp.ofLp (D v i x) ⬝ᵥ conductivity p.toReal 1
          (WithLp.ofLp (D u i x)) *ᵥ WithLp.ofLp (D v i x)) =ᵐ[(a).chartMeasure i] Q z i := by
        simpa only [hzv'] using hmatch i
      have hzA : z ∈ A := ⟨hzT, hz0, fun i => (hInt i).congr (hmatch' i)⟩
      have hE : (∑ i, ∫ x, WithLp.ofLp (D v i x) ⬝ᵥ conductivity p.toReal 1
          (WithLp.ofLp (D u i x)) *ᵥ WithLp.ofLp (D v i x) ∂(a).chartMeasure i) =
            qEnergy z := Finset.sum_congr rfl fun i _ => integral_congr_ae (hmatch' i)
      exact hd.not_ge ((hglb.1 ⟨z, hzA, rfl⟩).trans (hE ▸ hSum))
    · intro d hd
      obtain ⟨_, ⟨z, hz, rfl⟩, hzd⟩ := exists_lt_of_csInf_lt hSne hd
      exact hupper z hz hzd
  exact ⟨q, hglb, hF, tendsto_symmetricSecondQuotient_of_traceBregmanQuotient E L (T u) k q hF⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSubquadraticSecondVariation
