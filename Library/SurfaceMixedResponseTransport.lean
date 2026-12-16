import SurfaceIsometryAtlas
import SurfacePartitionPullback
import SurfaceChartPullback
import SurfaceMixedRecovery
import SurfaceChartMetricIsometry
import SurfaceIntrinsicEffectiveMetric

open Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N] [Fintype ι]
    (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N) (c : ι → RelativelyCompactSurfaceChart N)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) N)
    (hd : ∀ i, ((c i).pullbackChart e.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (horient' : ∀ i j, ∀ x ∈ (((c i).pullbackChart e.toHomeomorph).coordinateChange
      ((c j).pullbackChart e.toHomeomorph)).source,
      0 < (fderivWithin ℝ (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)) (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)).source x).det)

local notation "d" => (fun i => pullbackChart (c i) (Diffeomorph.toHomeomorph e))
local notation "a" => toSobolevChartFamily c hc horient
local notation "b" => toSobolevChartFamily d hd horient'

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)

local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Vq" => SobolevChartFamily.compatibleSubmodule (p := q) a hqTop
local notation "Wp" => SobolevChartFamily.compatibleSubmodule (p := p) b hpTop
local notation "Wq" => SobolevChartFamily.compatibleSubmodule (p := q) b hqTop
local notation "X" => BoundaryTraceSpace (p := q) c hc
local notation "Y" => BoundaryTraceSpace (p := q) d hd
local notation "T" => surfaceBoundaryTraceL c hc horient hq hqTop
local notation "S" => surfaceBoundaryTraceL d hd horient' hq hqTop

omit [CompactSpace M] [CompactSpace N] in
set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bulk_eq_of_transported_integrand
    (g : SurfaceMetricInCharts c) (g' : SurfaceMetricInCharts d) (σ : N → ℝ) (σ' : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hρ' : (ρ.pullbackSurface e).IsSubordinate (fun i => (d i).source))
    (hw : ∀ i x, x ∈ (c i).domain → ∀ ξ,
      σ ((c i).coordinates.symm x) * energyDensity p.toReal (g.coeff i x) ξ =
        σ' ((d i).coordinates.symm x) * energyDensity p.toReal (g'.coeff i x) ξ)
    (u : Vp) (v : Wp) (huv : ∀ i, v.1 i = u.1 i) :
    surfaceBulk hpTop c hc horient g σ ρ hρ u =
      surfaceBulk hpTop d hd horient' g' σ' (ρ.pullbackSurface e) hρ' v := by
  unfold surfaceBulk
  dsimp only
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
  let ξ := WithLp.ofLp (W1p.gradient (u.1 i) x)
  change ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x) *
      (energyDensity p.toReal (g.coeff i x) ξ / p.toReal) =
    ρ.pullbackSurface e i ((d i).coordinates.symm x) * σ' ((d i).coordinates.symm x) *
      (energyDensity p.toReal (g'.coeff i x) (WithLp.ofLp (W1p.gradient (v.1 i) x)) / p.toReal)
  rw [huv i]
  change _ = ρ.pullbackSurface e i ((d i).coordinates.symm x) *
    σ' ((d i).coordinates.symm x) * (energyDensity p.toReal (g'.coeff i x) ξ / p.toReal)
  simp only [SmoothPartitionOfUnity.pullbackSurface_apply, pullbackChart_coordinates_symm_apply]
  rw [show e (e.toHomeomorph.symm ((c i).coordinates.symm x)) = (c i).coordinates.symm x
    from e.toHomeomorph.apply_symm_apply _]
  have he := congrArg (fun t : ℝ => ρ i ((c i).coordinates.symm x) * (t / p.toReal)) (hw i x hx ξ)
  rw [pullbackChart_coordinates_symm_apply] at he
  simpa only [← mul_div_assoc, ← mul_assoc] using he

set_option maxHeartbeats 4900000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both homogeneous integrands can be transported together before taking
the trace infimum, with the transported Sobolev lift shared by the two laws. -/
theorem exists_surfaceMixedReducedEnergy_transport_of_integrands
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (g' : SurfaceMetricInCharts d)
    (σp σq : N → ℝ) (τp τq : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hpDensity : ∀ i x, x ∈ (c i).domain → ∀ ξ,
      σp ((c i).coordinates.symm x) * energyDensity p.toReal (g.coeff i x) ξ =
        τp ((d i).coordinates.symm x) * energyDensity p.toReal (g'.coeff i x) ξ)
    (hqDensity : ∀ i x, x ∈ (c i).domain → ∀ ξ,
      σq ((c i).coordinates.symm x) * energyDensity q.toReal (g.coeff i x) ξ =
        τq ((d i).coordinates.symm x) * energyDensity q.toReal (g'.coeff i x) ξ) :
    let ρ' := ρ.pullbackSurface e
    let hρ' : ρ'.IsSubordinate (fun i => (d i).source) := by
      simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using ρ.pullbackSurface_isSubordinate e hρ
    ∃ D : X ≃L[ℝ] Y,
      (∀ f i, (boundaryTraceCoordinatesL (p := q) d hd (D f) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := q) c hc f i : ℝ → ℝ)) ∧
      ∀ f, surfaceMixedReducedEnergy hpTop hq hqTop hpq d hd horient' g' τp τq ρ' hρ' (D f) =
        surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient g σp σq ρ hρ f := by
  intro ρ' hρ'
  have hI : e.toHomeomorph ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M :=
    e.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hinner' := pullbackChart_innerSource_cover c e.toHomeomorph hinner
  let E : Vq ≃L[ℝ] Wq := pullbackChartSobolevEquiv e.toHomeomorph c hc hd horient horient' hqTop hI
  obtain ⟨D, hD, hcoord⟩ := exists_pullbackChartTraceEquiv e.toHomeomorph c hc hd horient horient'
    hqTop hq hI hinner hinner'
  let : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  let : ∀ i, IsFiniteMeasure (volume.restrict ((b).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (d i).bounded_domain
  let J : Vq →L[ℝ] Vp := (a).compatibleExponent hpTop hqTop hpq
  let J' : Wq →L[ℝ] Wp := (b).compatibleExponent hpTop hqTop hpq
  let bulk (u : Vq) := surfaceBulk hqTop c hc horient g σq ρ hρ u +
    surfaceBulk hpTop c hc horient g σp ρ hρ (J u)
  let bulk' (v : Wq) := surfaceBulk hqTop d hd horient' g' τq ρ' hρ' v +
    surfaceBulk hpTop d hd horient' g' τp ρ' hρ' (J' v)
  have hbulk (u : Vq) : bulk u = bulk' (E u) := by
    apply congrArg₂ (· + ·)
    · exact bulk_eq_of_transported_integrand e c hc hd horient horient' hqTop g g' σq τq
        ρ hρ hρ' hqDensity u (E u) (fun _ => rfl)
    · apply bulk_eq_of_transported_integrand e c hc hd horient horient' hpTop g g' σp τp
        ρ hρ hρ' hpDensity (J u) (J' (E u))
      intro i
      change ((b).compatibleExponent hpTop hqTop hpq (E u)).1 i =
        ((a).compatibleExponent hpTop hqTop hpq u).1 i
      rw [(b).compatibleExponent_apply, (a).compatibleExponent_apply]
      rfl
  refine ⟨D, hcoord, fun f => ?_⟩
  change sInf (bulk' '' {v | S v = D f}) = sInf (bulk '' {u | T u = f})
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, hvE⟩
    obtain ⟨u, rfl⟩ := E.surjective v
    exact ⟨u, D.injective ((hD u).trans hv), (hbulk u).trans hvE⟩
  · rintro ⟨u, hu, huE⟩
    exact ⟨E u, (hD u).symm.trans (congrArg D hu), (hbulk u).symm.trans huE⟩


private theorem energyDensity_two_eq_of_rescaled_eq {G H : Mat₂} (hG : G.PosDef) (hH : H.PosDef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s • G = t • H) (ξ : Covector) :
    energyDensity 2 G ξ = energyDensity 2 H ξ := by
  have hs' : energyDensity 2 (s • G) ξ = energyDensity 2 G ξ := by
    rw [energyDensity_smul hs hG]
    norm_num
  have ht' : energyDensity 2 (t • H) ξ = energyDensity 2 H ξ := by
    rw [energyDensity_smul ht hH]
    norm_num
  exact hs'.symm.trans ((congrArg (fun C => energyDensity 2 C ξ) h).trans ht')

set_option maxHeartbeats 6200000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- An isometry of the effective metrics and pullback equality of the linear
weights transport the mixed boundary energy by the same diffeomorphism.
The two exponents may occur in either order. -/
theorem exists_surfaceMixedReducedEnergy_transport_of_gauge
    (hinner : (⋃ i, (c i).innerSource) = univ)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r) (hqType : q.toReal = 2 ∨ q.toReal = r)
    (g : IntrinsicMetric N) (g' : IntrinsicMetric M)
    (α σ : N → ℝ) (α' σ' : M → ℝ) (hα : α' = α ∘ e)
    (hσ : Continuous σ) (hσ' : Continuous σ') (hσpos : ∀ x, 0 < σ x) (hσpos' : ∀ x, 0 < σ' x)
    (hIso : PreservesIntrinsicMetric e.toHomeomorph (g'.effectiveMetric r σ' hσ' hσpos')
      (g.effectiveMetric r σ hσ hσpos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let ρ' := ρ.pullbackSurface e
    let hρ' : ρ'.IsSubordinate (fun i => (d i).source) := by
      simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using ρ.pullbackSurface_isSubordinate e hρ
    let weight (p : ℝ) : N → ℝ := if p = 2 then α else σ
    let weight' (p : ℝ) : M → ℝ := if p = 2 then α' else σ'
    let E := surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient
      (SurfaceMetricInCharts.ofIntrinsic c hc g) (weight p.toReal) (weight q.toReal) ρ hρ
    let E' := surfaceMixedReducedEnergy hpTop hq hqTop hpq d hd horient'
      (SurfaceMetricInCharts.ofIntrinsic d hd g') (weight' p.toReal) (weight' q.toReal) ρ' hρ'
    ∃ D : X ≃L[ℝ] Y,
      (∀ f i, (boundaryTraceCoordinatesL (p := q) d hd (D f) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := q) c hc f i : ℝ → ℝ)) ∧
      (∀ f, E' (D f) = E f) ∧
      (∀ f k, fderiv ℝ E' (D f) (D k) = fderiv ℝ E f k) := by
  intro ρ' hρ' weight weight' E E'
  let G := SurfaceMetricInCharts.ofIntrinsic c hc g
  let H := SurfaceMetricInCharts.ofIntrinsic d hd g'
  have hmatch (s : ℝ) (hs : s = 2 ∨ s = r) (i : ι) (x : ChartPlane) (hx : x ∈ (c i).domain)
      (ξ : Covector) :
      weight s ((c i).coordinates.symm x) * energyDensity s (G.coeff i x) ξ =
        weight' s ((d i).coordinates.symm x) * energyDensity s (H.coeff i x) ξ := by
    let y := (c i).coordinates.symm x
    let y' := (d i).coordinates.symm x
    have hy : e y' = y := e.toHomeomorph.apply_symm_apply y
    have hG := G.posDef i x ((c i).domain_subset_coordinateClosure (hc i) hx)
    have hH := H.posDef i x ((d i).domain_subset_coordinateClosure (hd i) hx)
    have hEq := intrinsicChartPlaneMetric_eqOn_domain_of_isometry e.toHomeomorph
      (e.mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0))
      (e.symm.mdifferentiable (by decide : (∞ : ℕ∞ω) ≠ 0))
      _ _ hIso (c i) (d i) (hc i) rfl hx
    have hScale : σ y ^ (2 / (2 - r)) • G.coeff i x =
        σ' y' ^ (2 / (2 - r)) • H.coeff i x := hEq.symm
    change (if s = 2 then α else σ) y * energyDensity s (G.coeff i x) ξ =
      (if s = 2 then α' else σ') y' * energyDensity s (H.coeff i x) ξ
    rcases hs with hs | hs
    · have ha : α' y' = α y := by rw [hα, Function.comp_apply, hy]
      rw [hs, ite_eq_left rfl, ite_eq_left rfl, ha, energyDensity_two_eq_of_rescaled_eq hG hH
        (Real.rpow_pos_of_pos (hσpos _) _) (Real.rpow_pos_of_pos (hσpos' _) _) hScale]
    · have he := congrArg (fun A => energyDensity r A ξ) hScale
      rw [energyDensity_effectiveMetric hr (hσpos y) hG, energyDensity_effectiveMetric hr (hσpos' y') hH] at he
      rw [hs, ite_eq_right hr, ite_eq_right hr]
      exact he
  obtain ⟨D, hDtrace, hDenergy⟩ :=
    exists_surfaceMixedReducedEnergy_transport_of_integrands e c hc hd horient horient' hpTop hq hqTop hpq
    hinner G H (weight p.toReal) (weight q.toReal) (weight' p.toReal) (weight' q.toReal) ρ hρ
    (hmatch _ hpType) (hmatch _ hqType)
  have hEq : E' ∘ D = E := funext hDenergy
  refine ⟨D, hDtrace, hDenergy, ?_⟩
  intro f k
  have hD := D.comp_right_fderiv (f := E') (x := f)
  rw [hEq] at hD
  exact (congrArg (fun B : X →L[ℝ] ℝ => B k) hD).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceMixedReducedEnergy_transport_of_integrands
#print axioms PLaplaceGenus.exists_surfaceMixedReducedEnergy_transport_of_gauge
