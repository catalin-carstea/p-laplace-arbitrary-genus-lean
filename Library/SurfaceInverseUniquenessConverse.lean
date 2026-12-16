import SurfaceInverseUniquenessCaller
import SurfaceLinearResponseTransport
import SurfaceMaximalBoundaryFixingCurrent

/-!
# Theorem A.1, converse direction

If a boundary-fixing diffeomorphism `Φ` of the bordered surface pulls the
conductivity density `C₂` back to `C₁` (`eq:push`), then the two weak linear
Dirichlet-to-Neumann maps coincide.

Proof outline.

* `pullbackEq_reading` (step B6): in the pulled-back charts `(c j) ∘ Φ`, the
  readings of `C₂` are related to those of `C₁` by the density transformation law
  of the mixed transitions. Hence `C₁` and the readings of `C₂` glue to a density
  on the combined atlas `c ⊔ Φ^* c` (`SurfaceConductivityDensity.glue`).
* `pulled_det_pos`: the same hypothesis forces the mixed transitions to preserve
  orientation, so the combined atlas is oriented.
* The common atlas identifies the `C₁` flux with the flux of the `C₂` readings on
  the pulled-back charts (`surfaceDensityFlux_eq_of_commonSections`), and
  `exists_surfaceDensityPullbackEquivs` identifies the latter with the `C₂` flux.
  Since `Φ` fixes the boundary, both identifications induce the same map of
  boundary traces, and the `C₁` harmonic lift transports to a `C₂` harmonic lift
  with the same response (`exists_weakDN_lift_of_pullbackEq`).
* The pulled-back charts lie only in the maximal atlas, so the transport is run in
  the saturated atlas and read back in the given one (`theorem_A1_converse`).
-/

open Set Filter MeasureTheory TopologicalSpace Matrix TauCeti Topology
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

section Jacobian

variable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The Jacobians of the two coordinate changes between atlas charts are
inverse at interior overlap points. -/
theorem jacobian_coordinateChange_symm_mul (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hp : p ∈ (c.source ∩ d.source) ∩ (𝓡∂ 2).interior M) :
    euclideanJacobian (fderiv ℝ (d.coordinateChange c) (d.coordinates p)) *
      euclideanJacobian (fderiv ℝ (c.coordinateChange d) (c.coordinates p)) = 1 := by
  let D := fderiv ℝ (c.coordinateChange d) (c.coordinates p)
  let E := fderiv ℝ (d.coordinateChange c) (d.coordinates p)
  let A := mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) c.coordinates.symm (c.coordinates p)
  let B := mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) d.coordinates.symm (d.coordinates p)
  have hAc : A = B ∘L D := extended_inverseChart_chain c d hc hd hp
  have hBc : B = A ∘L E := extended_inverseChart_chain d c hd hc ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hA : Function.Injective A := by
    have hsrc := c.source_subset hp.1.1
    have hi := intrinsicInverseChartDeriv_eq_extended c hc hsrc hp.2
    dsimp only [A]
    rw [← hi]
    exact (mdifferentiable_of_mem_atlas hc).symm.mfderiv_injective (c.chart.map_source hsrc)
  have hED : E ∘L D = ContinuousLinearMap.id ℝ SurfacePlane := by
    apply ContinuousLinearMap.ext
    intro v
    apply hA
    calc
      A (E (D v)) = B (D v) := (congrArg (fun L : SurfacePlane →L[ℝ] SurfacePlane => L (D v)) hBc).symm
      _ = A v := (congrArg (fun L : SurfacePlane →L[ℝ] SurfacePlane => L v) hAc).symm
  change euclideanJacobian E * euclideanJacobian D = 1
  rw [euclideanJacobian, euclideanJacobian, ← LinearMap.toMatrix_comp]
  change euclideanJacobian (E ∘L D) = 1
  rw [hED]
  exact LinearMap.toMatrix_id _

end Jacobian

/-- The density transformation law can be inverted along an inverse Jacobian. -/
theorem density_change_symm {J K C C' : Mat₂} (hKJ : K * J = 1)
    (h : C' = J.det⁻¹ • (J * C * Jᵀ)) :
    C = K.det⁻¹ • (K * C' * Kᵀ) := by
  have hdet : K.det * J.det = 1 := by rw [← Matrix.det_mul, hKJ, Matrix.det_one]
  have hK : K.det⁻¹ = J.det := (eq_inv_of_mul_eq_one_right hdet).symm
  have hT : Jᵀ * Kᵀ = 1 := by rw [← Matrix.transpose_mul, hKJ, Matrix.transpose_one]
  have hJ : J.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  rw [h, hK, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hJ, one_smul]
  calc C = (K * J) * C * (Jᵀ * Kᵀ) := by rw [hKJ, hT, Matrix.one_mul, Matrix.mul_one]
    _ = K * (J * C * Jᵀ) * Kᵀ := by simp only [Matrix.mul_assoc]


section Glue

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M} (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)

local notation "d" => (fun i => pullbackChart (c i) (Diffeomorph.toHomeomorph Φ))

include hc hd in
theorem pullbackChart_coordinateClosure_eq (i : ι) :
    (d i).coordinateClosure = (c i).coordinateClosure := by
  rw [coordinateClosure_eq_closure_domain _ (hd i), coordinateClosure_eq_closure_domain _ (hc i),
    pullbackChart_domain]

/-- The same coefficient readings, viewed in the pulled-back charts. -/
def SurfaceConductivityDensity.pulledReading (C : SurfaceConductivityDensity c) :
    SurfaceConductivityDensity d where
  coeff := C.coeff
  continuousOn i := by
    rw [pullbackChart_coordinateClosure_eq Φ hc hd i]
    exact C.continuousOn i
  posDef i q hq := by
    rw [pullbackChart_coordinateClosure_eq Φ hc hd i] at hq
    exact C.posDef i q hq
  change_coordinates i j q hq := by
    have hI : Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M = (𝓡∂ 2).interior M :=
      Φ.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
    have hq' : q ∈ (c i).overlapInterior (c j) := by
      have h := pullbackChart_overlapInterior (c i) (c j) Φ.toHomeomorph hI
      change q ∈ ((c i).pullbackChart Φ.toHomeomorph).overlapInterior
        ((c j).pullbackChart Φ.toHomeomorph) at hq
      rwa [h] at hq
    have hfun : ⇑(((c i).pullbackChart Φ.toHomeomorph).coordinateChange
        ((c j).pullbackChart Φ.toHomeomorph)) = ⇑((c i).coordinateChange (c j)) :=
      funext (pullbackChart_coordinateChange_apply (c i) (c j) Φ.toHomeomorph)
    intro J
    simp only [J, hfun]
    exact C.change_coordinates i j q hq'


set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- **Step B6.** If `Φ^* C₂ = C₁`, then the reading of `C₂` in the pulled-back
chart `d j = (c j) ∘ Φ` is related to the reading of `C₁` in `c i` by the
ordinary density transformation law of the mixed coordinate change. -/
theorem pullbackEq_reading {C₁ C₂ : SurfaceConductivityDensity c}
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) (i j : ι) (q : ChartPlane)
    (hq : q ∈ (c i).overlapInterior (d j)) :
    let J := euclideanJacobian (fderiv ℝ ((c i).coordinateChange (d j)) q)
    C₂.coeff j ((c i).coordinateChange (d j) q) = J.det⁻¹ • (J * C₁.coeff i q * Jᵀ) := by
  obtain ⟨x, ⟨⟨hxi, hxj⟩, hint⟩, rfl⟩ := hq
  have hxj' : Φ x ∈ (c j).source := by
    rw [pullbackChart_source] at hxj
    exact hxj
  have hx' : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxi
  have hval : (c i).coordinateChange (d j) ((c i).coordinates x) = (c j).coordinates (Φ x) := by
    change ((c j).pullbackChart Φ.toHomeomorph).coordinates
      ((c i).coordinates.symm ((c i).coordinates x)) = _
    rw [(c i).coordinates.left_inv hx']
    rfl
  intro J
  rw [hval]
  exact (hpull i j x hxi hxj' hint).2

set_option backward.isDefEq.respectTransparency false in
include hc hd in
omit [T2Space M] in
/-- The inverse mixed transformation law. -/
theorem pullbackEq_reading_symm {C₁ C₂ : SurfaceConductivityDensity c}
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) (i j : ι) (q : ChartPlane)
    (hq : q ∈ (d i).overlapInterior (c j)) :
    let K := euclideanJacobian (fderiv ℝ ((d i).coordinateChange (c j)) q)
    C₁.coeff j ((d i).coordinateChange (c j) q) = K.det⁻¹ • (K * C₂.coeff i q * Kᵀ) := by
  obtain ⟨x, ⟨⟨hxi, hxj⟩, hint⟩, rfl⟩ := hq
  have hxi' : Φ x ∈ (c i).source := by
    rw [pullbackChart_source] at hxi
    exact hxi
  have hx' : x ∈ ((c i).pullbackChart Φ.toHomeomorph).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
      ((c i).pullbackChart Φ.toHomeomorph).source_subset hxi
  have hval : (d i).coordinateChange (c j) ((d i).coordinates x) = (c j).coordinates x := by
    change (c j).coordinates (((c i).pullbackChart Φ.toHomeomorph).coordinates.symm
      (((c i).pullbackChart Φ.toHomeomorph).coordinates x)) = _
    rw [((c i).pullbackChart Φ.toHomeomorph).coordinates.left_inv hx']
  have hKJ := jacobian_coordinateChange_symm_mul (c j) (d i) (hc j) (hd i)
    (p := x) ⟨⟨hxj, hxi⟩, hint⟩
  have h := pullbackEq_reading Φ hpull j i ((c j).coordinates x)
    ⟨x, ⟨⟨hxj, hxi⟩, hint⟩, rfl⟩
  have hval' : (c j).coordinateChange (d i) ((c j).coordinates x) = (d i).coordinates x := by
    have hx'' : x ∈ (c j).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hxj
    change ((c i).pullbackChart Φ.toHomeomorph).coordinates
      ((c j).coordinates.symm ((c j).coordinates x)) = _
    rw [(c j).coordinates.left_inv hx'']
  rw [hval'] at h
  intro K
  rw [hval]
  exact density_change_symm hKJ h

/-- The two densities glued on the combined atlas `c ⊔ Φ^* c`. -/
def SurfaceConductivityDensity.glue {C₁ C₂ : SurfaceConductivityDensity c}
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) :
    SurfaceConductivityDensity (Sum.elim c d) where
  coeff := Sum.elim C₁.coeff C₂.coeff
  continuousOn
    | .inl i => C₁.continuousOn i
    | .inr i => (C₂.pulledReading Φ hc hd).continuousOn i
  posDef
    | .inl i => C₁.posDef i
    | .inr i => (C₂.pulledReading Φ hc hd).posDef i
  change_coordinates
    | .inl i, .inl j => C₁.change_coordinates i j
    | .inl i, .inr j => pullbackEq_reading Φ hpull i j
    | .inr i, .inl j => pullbackEq_reading_symm Φ hc hd hpull i j
    | .inr i, .inr j => (C₂.pulledReading Φ hc hd).change_coordinates i j

end Glue

section CommonDensity

/-- Restrict a conductivity density to a subfamily of charts. -/
def SurfaceConductivityDensity.restrict {M ι κ : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (C : SurfaceConductivityDensity c) (k : κ → ι) :
    SurfaceConductivityDensity (fun j => c (k j)) where
  coeff j := C.coeff (k j)
  continuousOn j := C.continuousOn (k j)
  posDef j := C.posDef (k j)
  change_coordinates i j := C.change_coordinates (k i) (k j)

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem cv_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem cv_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι] [Fintype κ]
  (c : ι ⊕ κ → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "cl" => (fun i => c (Sum.inl i))
local notation "cr" => (fun j => c (Sum.inr j))
local notation "hcl" => (fun i => hc (Sum.inl i))
local notation "hcr" => (fun j => hc (Sum.inr j))
local notation "hl" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "hr" => (fun i j => horient (Sum.inr i) (Sum.inr j))
local notation "a" => RelativelyCompactSurfaceChart.toSobolevChartFamily c hc horient
local notation "al" => RelativelyCompactSurfaceChart.toSobolevChartFamily cl hcl hl
local notation "ar" => RelativelyCompactSurfaceChart.toSobolevChartFamily cr hcr hr

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Density fluxes computed in two subfamilies of a common atlas agree on
restrictions of common compatible sections. -/
theorem surfaceDensityFlux_eq_of_commonSections
    (hcover : (⋃ i, (c i).source) = univ)
    (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (θ : SmoothPartitionOfUnity κ (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c (Sum.inl i)).source))
    (hθ : θ.IsSubordinate (fun j => (c (Sum.inr j)).source))
    (u w : (al).compatibleSubmodule (p := 2) cv_two_ne_top)
    (u' w' : (ar).compatibleSubmodule (p := 2) cv_two_ne_top)
    (v z : (a).compatibleSubmodule (p := 2) cv_two_ne_top)
    (hvL : ∀ i, v.1 (Sum.inl i) = u.1 i) (hzL : ∀ i, z.1 (Sum.inl i) = w.1 i)
    (hvR : ∀ j, v.1 (Sum.inr j) = u'.1 j) (hzR : ∀ j, z.1 (Sum.inr j) = w'.1 j) :
    surfaceDensityFlux hcl hl (C.restrict Sum.inl) ρ u.1 w.1 =
      surfaceDensityFlux hcr hr (C.restrict Sum.inr) θ u'.1 w'.1 := by
  obtain ⟨π, hπ⟩ := exists_surfaceChart_partition c hcover
  obtain ⟨σ, hσ, hσpos, hσcoord⟩ := exists_surfaceDensityWeight hc horient C π hπ
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  let G := C.realizingMetric hc horient g
  have h := metricFluxIntegral_eq_of_commonSections c hc horient cv_two_ne_top cv_one_lt_two
    G σ hσ (fun x => (hσpos x).le) ρ θ hρ hθ u w u' w' v z hvL hzL hvR hzR
  have hL := surfaceDensityFlux_eq_quadraticMetricFlux hcl hl (C.restrict Sum.inl)
    (g.restrict Sum.inl) (fun i q hq => hσcoord (Sum.inl i) q hq) ρ u.1 w.1
  have hR := surfaceDensityFlux_eq_quadraticMetricFlux hcr hr (C.restrict Sum.inr)
    (g.restrict Sum.inr) (fun i q hq => hσcoord (Sum.inr i) q hq) θ u'.1 w'.1
  exact hL.symm.trans (h.trans hR)

end CommonDensity

/-- Transport of a harmonic lift along two linear identifications that agree on traces. -/
theorem exists_lift_of_common_transport {V W X Y : Type*}
    {_ : AddCommGroup V} {_ : Module ℝ V} {_ : TopologicalSpace V}
    {_ : AddCommGroup W} {_ : Module ℝ W} {_ : TopologicalSpace W}
    {_ : AddCommGroup X} {_ : Module ℝ X} {_ : TopologicalSpace X}
    {_ : AddCommGroup Y} {_ : Module ℝ Y} {_ : TopologicalSpace Y}
    (T : V →L[ℝ] X) (S : W →L[ℝ] Y) (D : X ≃L[ℝ] Y) (A E : V ≃L[ℝ] W)
    (F₁ F₂ : V → V → ℝ) (F' : W → W → ℝ)
    (hB : ∀ u, D (T u) = S (A u)) (hD : ∀ u, D (T u) = S (E u))
    (h₁ : ∀ u w, F₁ u w = F' (A u) (A w)) (h₂ : ∀ u w, F₂ u w = F' (E u) (E w))
    (H₁ : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ) (hH₁ : ∀ f, T (H₁ f) = f)
    (hΛ₁ : ∀ f w, Λ f (T w) = F₁ (H₁ f) w) :
    ∃ H₂ : X →L[ℝ] V, (∀ f, T (H₂ f) = f) ∧ ∀ f w, Λ f (T w) = F₂ (H₂ f) w := by
  let H₂ : X →L[ℝ] V :=
    E.symm.toContinuousLinearMap.comp (A.toContinuousLinearMap.comp H₁)
  have hTw (w : V) : T (A.symm (E w)) = T w := by
    apply D.injective
    rw [hB, hD, A.apply_symm_apply]
  refine ⟨H₂, fun f => ?_, fun f w => ?_⟩
  · apply D.injective
    change D (T (E.symm (A (H₁ f)))) = D f
    rw [hD, E.apply_symm_apply, ← hB, hH₁]
  · change Λ f (T w) = F₂ (E.symm (A (H₁ f))) w
    rw [h₂, E.apply_symm_apply, ← hTw w, hΛ₁, h₁, A.apply_symm_apply]

section Transport

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem tr_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem tr_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (hd : ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hall : ∀ i j, ∀ q ∈ ((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) i).coordinateChange
      (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) j)).source,
    0 < (fderivWithin ℝ ((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) i).coordinateChange
      (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) j))
      ((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) i).coordinateChange
      (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a tr_two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) tr_one_lt_two tr_two_ne_top

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
include hd hall in
/-- A boundary-fixing diffeomorphism with `Φ^* C₂ = C₁` transports the weak
harmonic lift of `C₁` to a weak harmonic lift of `C₂` with the same response. -/
theorem exists_weakDN_lift_of_pullbackEq
    (hfix : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C₁ C₂ : SurfaceConductivityDensity c)
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (H₁ : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ) (hH₁ : ∀ f, T (H₁ f) = f)
    (hΛ₁ : ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₁ ρ (H₁ f).val w.val) :
    ∃ H₂ : X →L[ℝ] V, (∀ f, T (H₂ f) = f) ∧
      ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₂ ρ (H₂ f).val w.val := by
  let d := fun i => (c i).pullbackChart Φ.toHomeomorph
  let K := Sum.elim c d
  have horient' : ∀ i j, ∀ q ∈ ((d i).coordinateChange (d j)).source,
      0 < (fderivWithin ℝ ((d i).coordinateChange (d j))
        ((d i).coordinateChange (d j)).source q).det :=
    fun i j => hall (Sum.inr i) (Sum.inr j)
  have hK : ∀ i, (K i).chart ∈ atlas (EuclideanHalfSpace 2) M := by
    rintro (i | i)
    exacts [hc i, hd i]
  obtain ⟨E, D, hD, hcoord, -, hflux₂⟩ :=
    exists_surfaceDensityPullbackEquivs Φ c hc hd horient horient' hcover C₂
      (C₂.pulledReading Φ hc hd) (fun _ _ _ => rfl) ρ
  have hcover' : (⋃ i, (d i).innerSource) = univ :=
    pullbackChart_innerSource_cover c Φ.toHomeomorph hcover
  have hfix' : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → Φ.toHomeomorph x = x := hfix
  obtain ⟨A, B, hB, hcommon, hcoordB⟩ :=
    exists_atlasCoverTraceEquiv_preservingCoordinates K hK hall tr_one_lt_two tr_two_ne_top
      hcover hcover'
      (fun i => (c i).pullbackChart_innerBoundaryWindow Φ.toHomeomorph)
      (fun i => (c i).innerBoundaryOverlap_pullbackChart_eq Φ.toHomeomorph (hc i) hfix')
      (fun i => (c i).surfaceBoundaryTransition_pullbackChart_eqOn_id Φ.toHomeomorph (hc i) hfix')
  have hAll : B = D := by
    apply ContinuousLinearEquiv.ext
    funext g
    apply boundaryTraceCoordinatesL_injective (p := 2) d hd
    funext i
    apply Lp.ext
    have hAE := Filter.EventuallyEq.trans (hcoordB g i).symm (hcoord g i).symm
    have hwindow : (d i).innerBoundaryWindow = (c i).innerBoundaryWindow :=
      (c i).pullbackChart_innerBoundaryWindow Φ.toHomeomorph
    exact ae_mono (Measure.restrict_mono_set volume hwindow.le) hAE
  rw [hAll] at hB
  let η := ρ.pullbackSurface Φ
  have hη : η.IsSubordinate (fun i => (d i).source) := by
    simpa only [d, pullbackChart_source, Diffeomorph.coe_toHomeomorph] using
      ρ.pullbackSurface_isSubordinate Φ hρ
  have hKcover : (⋃ i, (K i).source) = univ := by
    refine eq_univ_of_univ_subset ?_
    intro x _
    have hx : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨Sum.inl i, (c i).innerSource_subset_source hi⟩
  let G := SurfaceConductivityDensity.glue Φ hc hd hpull
  have hflux₁ (u w : V) : surfaceDensityFlux hc horient C₁ ρ u.1 w.1 =
      surfaceDensityFlux hd horient' (C₂.pulledReading Φ hc hd) η (A u).1 (A w).1 := by
    obtain ⟨v, hvl, hvr⟩ := hcommon u
    obtain ⟨z, hzl, hzr⟩ := hcommon w
    exact surfaceDensityFlux_eq_of_commonSections K hK hall hKcover G ρ η hρ hη
      u w (A u) (A w) v z hvl hzl hvr hzr
  exact exists_lift_of_common_transport T
    (surfaceBoundaryTraceL d hd horient' tr_one_lt_two tr_two_ne_top) D A E
    (fun u w => surfaceDensityFlux hc horient C₁ ρ u.1 w.1)
    (fun u w => surfaceDensityFlux hc horient C₂ ρ u.1 w.1)
    (fun u w => surfaceDensityFlux hd horient' (C₂.pulledReading Φ hc hd) η u.1 w.1)
    hB hD hflux₁ hflux₂ H₁ Λ hH₁ hΛ₁

end Transport

section Orientation

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The determinants of the derivatives of a transition and of its inverse
multiply to one. -/
theorem coordinateChange_det_mul_symm (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hd : d.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {y : ChartPlane} (hy : y ∈ (c.coordinateChange d).target) :
    (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source
        ((c.coordinateChange d).symm y)).det *
      (fderivWithin ℝ (d.coordinateChange c) (d.coordinateChange c).source y).det = 1 := by
  set φ := c.coordinateChange d with hφdef
  have hsymm : d.coordinateChange c = φ.symm := rfl
  rw [hsymm]
  have hφ : ContDiffOn ℝ ∞ φ φ.source := (𝓡∂ 2).contDiffOn_extendCoordChange hc hd
  have hφ' : ContDiffOn ℝ ∞ φ.symm φ.target := (𝓡∂ 2).contDiffOn_extendCoordChange_symm hc hd
  have hx : φ.symm y ∈ φ.source := φ.map_target hy
  have hU : UniqueDiffOn ℝ φ.target := (𝓡∂ 2).uniqueDiffOn_extendCoordChange_target
  have hcomp : (fderivWithin ℝ φ φ.source (φ.symm y)).comp
      (fderivWithin ℝ φ.symm φ.target y) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderivWithin_comp y ((hφ _ hx).differentiableWithinAt (by simp))
      ((hφ' _ hy).differentiableWithinAt (by simp)) φ.mapsTo_symm (hU _ hy),
      fderivWithin_congr' φ.rightInvOn.eqOn hy, fderivWithin_id (hU _ hy)]
  have hdet := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    LinearMap.det L.toLinearMap) hcomp
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet
  exact hdet

/-- Positive orientation of a transition between smooth charts passes to the
inverse transition. -/
theorem coordinateChange_det_pos_symm (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hd : d.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hpos : ∀ q ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source q).det) :
    ∀ q ∈ (d.coordinateChange c).source,
      0 < (fderivWithin ℝ (d.coordinateChange c) (d.coordinateChange c).source q).det := by
  intro y hy
  have h1 := coordinateChange_det_mul_symm c d hc hd hy
  have hA := hpos _ ((c.coordinateChange d).map_target hy)
  exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).mp hA

/-- At interior model points a transition is differentiable and its
within-derivative is the ordinary derivative. -/
theorem coordinateChange_differentiableAt_of_interior (a b : RelativelyCompactSurfaceChart M)
    (ha : a.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hb : b.chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {q : ChartPlane} (hq : q ∈ (a.coordinateChange b).source)
    (hint : q ∈ interior (range (𝓡∂ 2))) :
    (a.coordinateChange b).source ∈ 𝓝 q ∧ DifferentiableAt ℝ (a.coordinateChange b) q ∧
      fderivWithin ℝ (a.coordinateChange b) (a.coordinateChange b).source q =
        fderiv ℝ (a.coordinateChange b) q := by
  have hs : (a.coordinateChange b).source ∈ 𝓝 q := by
    have h1 := (𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin hq
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.mp hint)] at h1
  exact ⟨hs, (((𝓡∂ 2).contDiffOn_extendCoordChange ha hb q hq).contDiffAt hs).differentiableAt
    (by simp), fderivWithin_of_mem_nhds hs⟩

section PulledOrientation

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)

set_option backward.isDefEq.respectTransparency false in
include hc horient in
/-- At interior points, `Φ^* C₂ = C₁` forces the mixed transitions to
preserve orientation. -/
theorem pulled_det_pos_of_interior (hcover : (⋃ i, (c i).innerSource) = univ)
    {C₁ C₂ : SurfaceConductivityDensity c}
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) (i j : ι) {q : ChartPlane}
    (hq : q ∈ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source)
    (hint : q ∈ interior (range (𝓡∂ 2))) :
    0 < (fderivWithin ℝ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph))
      ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source q).det := by
  have hmax : ∀ k, (c k).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun k => IsManifold.subset_maximalAtlas (hc k)
  have hdmax : ∀ k, ((c k).pullbackChart Φ.toHomeomorph).chart ∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun k => (c k).pullbackChart_mem_maximalAtlas Φ (hmax k)
  have hq1 : q ∈ (c i).coordinates.target := hq.1
  have hq2 : (c i).coordinates.symm q ∈
      ((c j).pullbackChart Φ.toHomeomorph).coordinates.source := hq.2
  set x := (c i).coordinates.symm q with hx
  have hxi : x ∈ (c i).chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
      (c i).coordinates.map_target hq1
  have hxj : Φ x ∈ (c j).chart.source := by
    have h : x ∈ ((c j).pullbackChart Φ.toHomeomorph).chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hq2
    rw [pullbackChart_chart_source] at h
    exact h
  have hqx : (c i).coordinates x = q := (c i).coordinates.right_inv hq1
  have hxint : x ∈ (𝓡∂ 2).interior M := by
    change (𝓡∂ 2).IsInteriorPoint x
    rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (hc i) hxi]
    change (c i).coordinates x ∈ interior (c i).coordinates.target
    have hq1' : q ∈ (𝓡∂ 2).symm ⁻¹' (c i).chart.target ∩ range (𝓡∂ 2) := by
      rw [← OpenPartialHomeomorph.extend_target]
      exact hq1
    rw [hqx, OpenPartialHomeomorph.extend_target, interior_inter,
      ((c i).chart.open_target.preimage (𝓡∂ 2).continuous_symm).interior_eq]
    exact ⟨hq1'.1, hint⟩
  have hΦint : Φ x ∈ (𝓡∂ 2).interior M := by
    have hI : Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M = (𝓡∂ 2).interior M :=
      Φ.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
    have h : x ∈ Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M := by rw [hI]; exact hxint
    exact h
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ▸ mem_univ x : x ∈ ⋃ k, (c k).innerSource)
  obtain ⟨l, hl⟩ := mem_iUnion.mp (hcover ▸ mem_univ (Φ x) : Φ x ∈ ⋃ l, (c l).innerSource)
  have hk' := (c k).innerSource_subset_source hk
  have hl' := (c l).innerSource_subset_source hl
  have hkc : x ∈ (c k).chart.source := (c k).source_subset hk'
  have hlc : Φ x ∈ (c l).chart.source := (c l).source_subset hl'
  set f₁ := (c i).coordinateChange (c k) with hf₁
  set f₂ := (c k).coordinateChange ((c l).pullbackChart Φ.toHomeomorph) with hf₂
  set f₃ := (c l).coordinateChange (c j) with hf₃
  set φ := (c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph) with hφ
  set q₂ := (c k).coordinates x with hq₂
  set q₃ := (c l).coordinates (Φ x) with hq₃
  have hq₁s : q ∈ f₁.source := by
    rw [← hqx, hf₁, ← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hxi, hkc⟩
  have hq₂s : q₂ ∈ f₂.source := by
    rw [hf₂, ← OpenPartialHomeomorph.extend_image_source_inter]
    refine mem_image_of_mem _ ⟨hkc, ?_⟩
    rw [pullbackChart_chart_source]
    exact hlc
  have hq₃s : q₃ ∈ f₃.source := by
    rw [hf₃, ← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hlc, hxj⟩
  have hxi' : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hxi
  have hxk' : x ∈ (c k).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hkc
  have hf₁q : f₁ q = q₂ := by
    rw [← hqx]
    change (c k).coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
    rw [(c i).coordinates.left_inv hxi']
  have hf₂q : f₂ q₂ = q₃ := by
    change ((c l).pullbackChart Φ.toHomeomorph).coordinates
      ((c k).coordinates.symm ((c k).coordinates x)) = _
    rw [(c k).coordinates.left_inv hxk']
    rfl
  have hq₂int : q₂ ∈ interior (range (𝓡∂ 2)) :=
    (c k).chart.interior_extend_target_subset_interior_range
      (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (hc k) hkc).mp hxint)
  have hq₃int : q₃ ∈ interior (range (𝓡∂ 2)) :=
    (c l).chart.interior_extend_target_subset_interior_range
      (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (hc l) hlc).mp hΦint)
  obtain ⟨hs₁, hd₁, he₁⟩ :=
    coordinateChange_differentiableAt_of_interior (c i) (c k) (hmax i) (hmax k) hq₁s hint
  obtain ⟨hs₂, hd₂, he₂⟩ :=
    coordinateChange_differentiableAt_of_interior (c k) _ (hmax k) (hdmax l) hq₂s hq₂int
  obtain ⟨-, hd₃, he₃⟩ :=
    coordinateChange_differentiableAt_of_interior (c l) (c j) (hmax l) (hmax j) hq₃s hq₃int
  obtain ⟨-, -, heφ⟩ :=
    coordinateChange_differentiableAt_of_interior (c i) _ (hmax i) (hdmax j) hq hint
  have hev : (φ : ChartPlane → ChartPlane) =ᶠ[𝓝 q] f₃ ∘ f₂ ∘ f₁ := by
    have h2 : ∀ᶠ y in 𝓝 q, f₁ y ∈ f₂.source :=
      hd₁.continuousAt.preimage_mem_nhds (by rw [hf₁q]; exact hs₂)
    filter_upwards [hs₁, h2] with y hy1 hy2
    have hy1' : (c i).coordinates.symm y ∈ (c k).coordinates.source := hy1.2
    have h3 : (c i).coordinates.symm y ∈
        ((c l).pullbackChart Φ.toHomeomorph).coordinates.source := by
      have h : (c k).coordinates.symm (f₁ y) ∈
          ((c l).pullbackChart Φ.toHomeomorph).coordinates.source := hy2.2
      have hfy : f₁ y = (c k).coordinates ((c i).coordinates.symm y) := rfl
      rwa [hfy, (c k).coordinates.left_inv hy1'] at h
    have h4 : Φ ((c i).coordinates.symm y) ∈ (c l).coordinates.source := by
      simp only [coordinates, OpenPartialHomeomorph.extend_source, pullbackChart_chart_source]
        at h3 ⊢
      exact h3
    change (c j).coordinates (Φ ((c i).coordinates.symm y)) =
      (c j).coordinates ((c l).coordinates.symm (((c l).pullbackChart Φ.toHomeomorph).coordinates
        ((c k).coordinates.symm ((c k).coordinates ((c i).coordinates.symm y)))))
    rw [(c k).coordinates.left_inv hy1']
    change _ = (c j).coordinates ((c l).coordinates.symm ((c l).coordinates
      (Φ ((c i).coordinates.symm y))))
    rw [(c l).coordinates.left_inv h4]
  have hd₂' : DifferentiableAt ℝ f₂ (f₁ q) := hf₁q ▸ hd₂
  have hd₃' : DifferentiableAt ℝ f₃ (f₂ (f₁ q)) := by rw [hf₁q, hf₂q]; exact hd₃
  have hderiv : fderiv ℝ φ q = (fderiv ℝ f₃ q₃).comp ((fderiv ℝ f₂ q₂).comp (fderiv ℝ f₁ q)) := by
    rw [hev.fderiv_eq, fderiv_comp q hd₃' (hd₂'.comp q hd₁), fderiv_comp q hd₂' hd₁, Function.comp_apply, hf₁q, hf₂q]
  have hpos₁ : 0 < (fderiv ℝ f₁ q).det := he₁ ▸ horient i k q hq₁s
  have hpos₃ : 0 < (fderiv ℝ f₃ q₃).det := he₃ ▸ horient l j q₃ hq₃s
  have hpos₂ : 0 < (fderiv ℝ f₂ q₂).det := by
    have h := (hpull k l x hk' hl' hxint).1
    change 0 < (euclideanJacobian (fderiv ℝ f₂ q₂)).det at h
    rwa [euclideanJacobian, LinearMap.det_toMatrix] at h
  rw [heφ, hderiv]
  change 0 < LinearMap.det ((fderiv ℝ f₃ q₃).comp ((fderiv ℝ f₂ q₂).comp
    (fderiv ℝ f₁ q))).toLinearMap
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos hpos₃ (mul_pos hpos₂ hpos₁)

include hc horient in
/-- `Φ^* C₂ = C₁` forces every mixed transition `c i → Φ^* c j` to preserve
orientation, up to the boundary of the model half-plane. -/
theorem pulled_det_pos (hcover : (⋃ i, (c i).innerSource) = univ)
    {C₁ C₂ : SurfaceConductivityDensity c}
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) (i j : ι) :
    ∀ q ∈ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph))
        ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source q).det := by
  intro q hq
  have hmi : (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    IsManifold.subset_maximalAtlas (hc i)
  have hmj := (c j).pullbackChart_mem_maximalAtlas Φ (IsManifold.subset_maximalAtlas (hc j))
  set φ := (c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph) with hφ
  let F : ChartPlane → ℝ := fun y => (fderivWithin ℝ φ φ.source y).det
  have hFc : ContinuousWithinAt F φ.source q :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (((𝓡∂ 2).contDiffOn_extendCoordChange hmi hmj).continuousOn_fderivWithin
        (𝓡∂ 2).uniqueDiffOn_extendCoordChange_source (by simp))) q hq
  have hne : F q ≠ 0 := by
    have h := coordinateChange_det_mul_symm (c i) _ hmi hmj (φ.map_source hq)
    rw [φ.left_inv hq] at h
    exact left_ne_zero_of_mul_eq_one h
  have hqr : q ∈ range (𝓡∂ 2) := by
    have h : q ∈ (c i).coordinates.target := hq.1
    exact (c i).chart.extend_target_subset_range h
  have hq0 : 0 ≤ q 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hqr
    exact hqr
  let e₀ : ChartPlane := EuclideanSpace.single 0 1
  let g : ℝ → ChartPlane := fun t => q + t • e₀
  have hgint : ∀ t, 0 < t → g t ∈ interior (range (𝓡∂ 2)) := by
    intro t ht
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0 < (q + t • e₀) 0
    simp [e₀]
    linarith
  have hcont : Tendsto g (𝓝 0) (𝓝 q) := by
    have hc' : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa [g] using hc'.tendsto 0
  have hrange : Tendsto g (𝓝[>] 0) (𝓝[range (𝓡∂ 2)] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => interior_subset (hgint t ht)⟩
  have hgt : Tendsto g (𝓝[>] 0) (𝓝[φ.source] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrange.mono_right nhdsWithin_le_nhds,
      hrange.eventually ((𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin hq)⟩
  have hlim : Tendsto (F ∘ g) (𝓝[>] 0) (𝓝 (F q)) := hFc.tendsto.comp hgt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (F ∘ g) t := by
    filter_upwards [hgt.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with t hts ht
    exact (pulled_det_pos_of_interior hc horient Φ hcover hpull i j hts (hgint t ht)).le
  exact lt_of_le_of_ne (ge_of_tendsto hlim hev) (Ne.symm hne)

end PulledOrientation

end Orientation


section Orientation
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {c : ι → RelativelyCompactSurfaceChart M}

/-- The orientation condition on the combined atlas `c ⊔ Φ^* c` reduces to the
two mixed families of transitions. -/
theorem pulledAtlas_orientation
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcross : ∀ i j, ∀ q ∈ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph))
        ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source q).det)
    (hcross' : ∀ i j, ∀ q ∈ (((c i).pullbackChart Φ.toHomeomorph).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ (((c i).pullbackChart Φ.toHomeomorph).coordinateChange (c j))
        (((c i).pullbackChart Φ.toHomeomorph).coordinateChange (c j)).source q).det) :
    let K := Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)
    ∀ i j, ∀ q ∈ ((K i).coordinateChange (K j)).source,
      0 < (fderivWithin ℝ ((K i).coordinateChange (K j))
        ((K i).coordinateChange (K j)).source q).det := by
  intro K i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact horient i j
    | inr j => exact hcross i j
  | inr i =>
    cases j with
    | inl j => exact hcross' i j
    | inr j =>
      intro q hq
      have hf : ⇑(((c i).pullbackChart Φ.toHomeomorph).coordinateChange
          ((c j).pullbackChart Φ.toHomeomorph)) = ⇑((c i).coordinateChange (c j)) :=
        funext (pullbackChart_coordinateChange_apply (c i) (c j) Φ.toHomeomorph)
      change q ∈ (((c i).pullbackChart Φ.toHomeomorph).coordinateChange
          ((c j).pullbackChart Φ.toHomeomorph)).source at hq
      change 0 < (fderivWithin ℝ (((c i).pullbackChart Φ.toHomeomorph).coordinateChange
          ((c j).pullbackChart Φ.toHomeomorph))
        (((c i).pullbackChart Φ.toHomeomorph).coordinateChange
          ((c j).pullbackChart Φ.toHomeomorph)).source q).det
      rw [pullbackChart_coordinateChange_source] at hq ⊢
      rw [hf]
      exact horient i j q hq

end Orientation

section Maximal

variable {M ι : Type*} [tm : TopologicalSpace M] [cm : ChartedSpace (EuclideanHalfSpace 2) M]
  [im : IsManifold (𝓡∂ 2) ∞ M] {c : ι → RelativelyCompactSurfaceChart M}

/-- View a conductivity density over the enlarged atlas. -/
def SurfaceConductivityDensity.surfaceMaximal (C : SurfaceConductivityDensity c) :
    @SurfaceConductivityDensity M ι tm (@surfaceMaximalChartedSpace M tm cm im) c := by
  let f := C.coeff
  have h₁ := C.continuousOn
  have h₂ := C.posDef
  have h₃ := C.change_coordinates
  letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
  exact { coeff := f, continuousOn := h₁, posDef := h₂, change_coordinates := h₃ }

end Maximal

attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem a1c_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem a1c_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [tm : TopologicalSpace M] [T2Space M] [Fintype ι]
    [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a a1c_two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) a1c_one_lt_two a1c_two_ne_top

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Theorem A.1, converse direction.** If a diffeomorphism `Φ` fixing `∂M`
pointwise satisfies `Φ^* C₂ = C₁`, the two weak linear Dirichlet-to-Neumann maps
coincide. The boundary-centred chart `root` is only used to produce the harmonic
lift and response of `C₁`, as in `theorem_A1_inverse`. -/
theorem theorem_A1_converse [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) :
    SameWeakLinearDN hc horient C₁ C₂ := by
  have hsrc : (⋃ i, (c i).source) = univ := by
    refine eq_univ_of_univ_subset ?_
    intro x _
    have hx : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_partition c hsrc
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  obtain ⟨H₁, Λ, hH₁, hΛ₁, -, -⟩ :=
    exists_surfaceDensity_linearBoundaryResponse hc horient C₁ g hcover root hroot ρ hρ
  obtain ⟨H₂, hH₂, hΛ₂⟩ : ∃ H₂ : X →L[ℝ] V, (∀ f, T (H₂ f) = f) ∧
      ∀ f (w : V), Λ f (T w) = surfaceDensityFlux hc horient C₂ ρ (H₂ f).val w.val := by
    have hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
      fun i => IsManifold.subset_maximalAtlas (hc i)
    have hd' := fun i => (c i).pullbackChart_mem_maximalAtlas Φ (hc' i)
    have hcross := fun i j => pulled_det_pos hc horient Φ hcover hpull i j
    have hall := pulledAtlas_orientation Φ horient hcross
      (fun i j => coordinateChange_det_pos_symm (c j) _ (hc' j) (hd' i) (hcross j i))
    let Φ' := Φ.surfaceMaximal
    let C₁' := C₁.surfaceMaximal
    let C₂' := C₂.surfaceMaximal
    let ρ' := ρ.surfaceMaximal
    have hρ' := ρ.surfaceMaximal_isSubordinate hρ
    let _ : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
    let _ : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
    have hpull' : SurfaceConductivityDensity.PullbackEq c Φ' C₁' C₂' := hpull
    exact exists_weakDN_lift_of_pullbackEq Φ' hc' horient hd' hall (fun x hx => hfix x hx)
      hcover C₁' C₂' hpull' ρ' hρ' H₁ Λ hH₁ hΛ₁
  exact ⟨ρ, hρ, H₁, H₂, Λ, hH₁, hH₂, hΛ₁, hΛ₂⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.pullbackEq_reading
#print axioms PLaplaceGenus.pulled_det_pos
#print axioms PLaplaceGenus.exists_weakDN_lift_of_pullbackEq
#print axioms PLaplaceGenus.theorem_A1_converse
