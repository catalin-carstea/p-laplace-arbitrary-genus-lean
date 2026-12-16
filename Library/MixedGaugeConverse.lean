import SurfaceMixedResponseTransport
import SurfaceBoundaryFixingCurrent
import SurfaceFluxPartition

/-!
# Theorem 11.5 (`th:mixedrecovery`): converse direction on one trace space

Let `Φ` be a smooth boundary-fixing diffeomorphism satisfying `eq:mixgauge`,
`α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁` (`r ≠ 2`). Then the mixed
reduced energies of `(g₁, α₁, σ₁)` and `(g₂, α₂, σ₂)`, computed in the **same** finite atlas
`c` with the **same** partition `ρ`, coincide as functions on the **same** trace space
`X_q = BoundaryTraceSpace (p := q) c hc`, `q = max(2, r)`; hence their derivatives (the mixed
boundary maps, i.e. the weak currents on the full trace space) coincide.

The proof composes two identifications of `X_q(c)` with the trace space of the pulled-back
atlas `d i = (c i).pullbackChart Φ`:

* the transport `D` of `exists_surfaceMixedReducedEnergy_transport_of_gauge`, which carries
  the mixed energy of data 2 in `c` to that of data 1 in `d`;
* the cover equivalence `B` of the combined atlas `Sum.elim c d`
  (`exists_atlasCoverTraceEquiv_preservingCoordinates`), which carries the mixed energy of
  data 1 in `c` to that of data 1 in `d` (atlas independence, proved here from
  `metricFluxIntegral_eq_of_commonSections`).

Because `Φ` fixes `∂M` pointwise, the inner boundary windows of `c i` and `d i` coincide and the
boundary transition between them is the identity (`SurfaceFixedBoundaryCharts.lean`); both `D`
and `B` then preserve the scalar boundary coordinates, so `B = D`. This is the explicit boundary
identification: traces are unchanged, `boundaryTraceCoordinatesL d (D f) i = boundaryTraceCoordinatesL c f i`
a.e. on each window (`mixedGauge_boundaryIdentification`).

* `mg_surfaceBulk_eq_metricFlux` : the bulk energy as a diagonal flux pairing.
* `mg_surfaceBulk_eq_of_commonSection` : atlas independence of the bulk energy.
* `mg_surfaceMixedReducedEnergy_eq_of_coverEquiv` : atlas independence of the mixed energy.
* `mixedGauge_boundaryIdentification` : the gauge transport is the cover identification.
* `surfaceMixedReducedEnergy_eq_of_mixedGauge` : equal mixed reduced energies on `X_q(c)`.
* `surfaceMixedCurrent_eq_of_mixedGauge` : equal mixed boundary maps (derivatives) on `X_q(c)`.
* `surfaceMixedCurrent_unique_eq_of_mixedGauge` : any two weak mixed currents agree.
-/

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

section Bulk

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 1600000 in
/-- The weighted bulk energy is the diagonal weighted flux pairing divided by the exponent. -/
theorem mg_surfaceBulk_eq_metricFlux
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    surfaceBulk hpTop c hc horient g σ ρ hρ u =
      (toSobolevChartFamily c hc horient).metricFluxIntegral
        (surfaceWeightedPartition c hc horient g σ ρ hρ).metric
        (surfaceWeightedPartition c hc horient g σ ρ hρ).weighted u.1 u.1 / p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  unfold surfaceBulk SobolevChartFamily.metricFluxIntegral
  dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem
    ((toSobolevChartFamily c hc horient).domain i).isOpen.measurableSet] with q hq
  have hg := g.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq)
  change ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q) *
      (energyDensity p.toReal (g.coeff i q) (WithLp.ofLp (W1p.gradient (u.1 i) q)) / p.toReal) =
    ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q) *
      fluxPair p.toReal (g.coeff i q) (WithLp.ofLp (W1p.gradient (u.1 i) q))
        (WithLp.ofLp (W1p.gradient (u.1 i) q)) / p.toReal
  rw [fluxPair_self_eq_energyDensity hp0 hg]
  exact (mul_div_assoc _ _ _).symm

variable (C : ι ⊕ ι → RelativelyCompactSurfaceChart M)
    (hC : ∀ i, (C i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horientC : ∀ i j, ∀ x ∈ ((C i).coordinateChange (C j)).source,
      0 < (fderivWithin ℝ ((C i).coordinateChange (C j))
        ((C i).coordinateChange (C j)).source x).det)

local notation "cl" => (fun i => C (Sum.inl i))
local notation "cr" => (fun i => C (Sum.inr i))
local notation "hcl" => (fun i => hC (Sum.inl i))
local notation "hcr" => (fun i => hC (Sum.inr i))
local notation "hl" => (fun i j => horientC (Sum.inl i) (Sum.inl j))
local notation "hr" => (fun i j => horientC (Sum.inr i) (Sum.inr j))
local notation "a" => toSobolevChartFamily C hC horientC
local notation "al" => toSobolevChartFamily cl hcl hl
local notation "ar" => toSobolevChartFamily cr hcr hr

set_option maxHeartbeats 2000000 in
/-- The bulk energy of a section is independent of the covering subfamily when both
representatives restrict from one compatible section of the combined atlas. -/
theorem mg_surfaceBulk_eq_of_commonSection
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts C) (σ : M → ℝ) (hσ : Continuous σ) (hσnn : ∀ x, 0 ≤ σ x)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (C (Sum.inl i)).source))
    (hθ : θ.IsSubordinate (fun i => (C (Sum.inr i)).source))
    (u : (al).compatibleSubmodule hpTop) (u' : (ar).compatibleSubmodule hpTop)
    (v : (a).compatibleSubmodule hpTop)
    (hvL : ∀ i, v.1 (Sum.inl i) = u.1 i) (hvR : ∀ j, v.1 (Sum.inr j) = u'.1 j) :
    surfaceBulk hpTop cl hcl hl (g.restrict Sum.inl) σ ρ hρ u =
      surfaceBulk hpTop cr hcr hr (g.restrict Sum.inr) σ θ hθ u' := by
  have h := metricFluxIntegral_eq_of_commonSections C hC horientC hpTop hp g σ hσ hσnn ρ θ hρ hθ
    u u u' u' v v hvL hvL hvR hvR
  rw [mg_surfaceBulk_eq_metricFlux cl hcl hl hp hpTop, mg_surfaceBulk_eq_metricFlux cr hcr hr hp hpTop]
  exact congrArg (fun t : ℝ => t / p.toReal) h

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- Atlas independence of the mixed reduced energy: a cover equivalence of the two
subfamilies of a combined atlas carries one mixed boundary energy to the other. -/
theorem mg_surfaceMixedReducedEnergy_eq_of_coverEquiv
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    (g : SurfaceMetricInCharts C) (σp σq : M → ℝ)
    (hσp : Continuous σp) (hσq : Continuous σq) (hσpnn : ∀ x, 0 ≤ σp x) (hσqnn : ∀ x, 0 ≤ σq x)
    (ρ θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (C (Sum.inl i)).source))
    (hθ : θ.IsSubordinate (fun i => (C (Sum.inr i)).source))
    (A : (al).compatibleSubmodule (p := q) hqTop ≃L[ℝ] (ar).compatibleSubmodule (p := q) hqTop)
    (B : BoundaryTraceSpace (p := q) cl hcl ≃L[ℝ] BoundaryTraceSpace (p := q) cr hcr)
    (hB : ∀ u, B (surfaceBoundaryTraceL cl hcl hl hq hqTop u) =
      surfaceBoundaryTraceL cr hcr hr hq hqTop (A u))
    (hcommon : ∀ u : (al).compatibleSubmodule (p := q) hqTop,
      ∃ v : (a).compatibleSubmodule (p := q) hqTop,
        (∀ i, v.1 (Sum.inl i) = u.1 i) ∧ (∀ j, v.1 (Sum.inr j) = (A u).1 j))
    (f : BoundaryTraceSpace (p := q) cl hcl) :
    surfaceMixedReducedEnergy hpTop hq hqTop hpq cr hcr hr (g.restrict Sum.inr) σp σq θ hθ (B f) =
      surfaceMixedReducedEnergy hpTop hq hqTop hpq cl hcl hl (g.restrict Sum.inl) σp σq ρ hρ f := by
  let _ : ∀ i, IsFiniteMeasure (volume.restrict ((al).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (C (Sum.inl i)).bounded_domain
  let _ : ∀ i, IsFiniteMeasure (volume.restrict ((ar).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (C (Sum.inr i)).bounded_domain
  let _ : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (C i).bounded_domain
  let J := (al).compatibleExponent hpTop hqTop hpq
  let J' := (ar).compatibleExponent hpTop hqTop hpq
  let JC := (a).compatibleExponent hpTop hqTop hpq
  let bulk (u : (al).compatibleSubmodule (p := q) hqTop) :=
    surfaceBulk hqTop cl hcl hl (g.restrict Sum.inl) σq ρ hρ u +
      surfaceBulk hpTop cl hcl hl (g.restrict Sum.inl) σp ρ hρ (J u)
  let bulk' (v : (ar).compatibleSubmodule (p := q) hqTop) :=
    surfaceBulk hqTop cr hcr hr (g.restrict Sum.inr) σq θ hθ v +
      surfaceBulk hpTop cr hcr hr (g.restrict Sum.inr) σp θ hθ (J' v)
  have hbulk (u : (al).compatibleSubmodule (p := q) hqTop) : bulk u = bulk' (A u) := by
    obtain ⟨v, hvl, hvr⟩ := hcommon u
    apply congrArg₂ (· + ·)
    · exact mg_surfaceBulk_eq_of_commonSection C hC horientC hq hqTop g σq hσq hσqnn ρ θ hρ hθ
        u (A u) v hvl hvr
    · refine mg_surfaceBulk_eq_of_commonSection C hC horientC hp hpTop g σp hσp hσpnn ρ θ hρ hθ
        (J u) (J' (A u)) (JC v) (fun i => ?_) (fun j => ?_)
      · change ((a).compatibleExponent hpTop hqTop hpq v).1 (Sum.inl i) =
          ((al).compatibleExponent hpTop hqTop hpq u).1 i
        rw [(a).compatibleExponent_apply, (al).compatibleExponent_apply, hvl i]
        rfl
      · change ((a).compatibleExponent hpTop hqTop hpq v).1 (Sum.inr j) =
          ((ar).compatibleExponent hpTop hqTop hpq (A u)).1 j
        rw [(a).compatibleExponent_apply, (ar).compatibleExponent_apply, hvr j]
        rfl
  change sInf (bulk' '' {v | surfaceBoundaryTraceL cr hcr hr hq hqTop v = B f}) =
    sInf (bulk '' {u | surfaceBoundaryTraceL cl hcl hl hq hqTop u = f})
  congr 1
  ext s
  constructor
  · rintro ⟨v, hv, hvs⟩
    obtain ⟨u, rfl⟩ := A.surjective v
    exact ⟨u, B.injective ((hB u).trans hv), (hbulk u).trans hvs⟩
  · rintro ⟨u, hu, hus⟩
    exact ⟨A u, (hB u).symm.trans (congrArg B hu), (hbulk u).symm.trans hus⟩

end Bulk

section Gauge

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- The linear (`s = 2`) or nonlinear (`s ≠ 2`) coefficient of the mixed law at exponent `s`.
This is the weight selector used by `exists_surfaceMixedReducedEnergy_transport_of_gauge`. -/
noncomputable def mixedWeight (α σ : M → ℝ) (s : ℝ) : M → ℝ := if s = 2 then α else σ

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] in
theorem mixedWeight_continuous {α σ : M → ℝ} (hα : Continuous α) (hσ : Continuous σ) (s : ℝ) :
    Continuous (mixedWeight α σ s) := by
  unfold mixedWeight; split_ifs <;> assumption

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] in
theorem mixedWeight_pos {α σ : M → ℝ} (hα : ∀ x, 0 < α x) (hσ : ∀ x, 0 < σ x) (s : ℝ) (x : M) :
    0 < mixedWeight α σ s x := by
  unfold mixedWeight; split_ifs
  · exact hα x
  · exact hσ x

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Boundary identification.** Let `Φ` fix `∂M` pointwise and let `d i` be the pullback of
`c i` by `Φ`. The trace equivalence `D : X_q(c) ≃ X_q(d)` produced by the gauge transport and
the cover equivalence `B` of the combined atlas are the same map, and both leave every scalar
boundary coordinate unchanged on the inner boundary windows (which coincide). -/
theorem mixedGauge_boundaryIdentification
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (c d : ι → RelativelyCompactSurfaceChart M)
    (hdc : d = fun i => (c i).pullbackChart Φ.toHomeomorph)
    (hC : ∀ i, (Sum.elim c d i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horientC : ∀ i j, ∀ x ∈ ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source,
      0 < (fderivWithin ℝ ((Sum.elim c d i).coordinateChange (Sum.elim c d j))
        ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source x).det)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hqTop : q ≠ ⊤)
    (D : BoundaryTraceSpace (p := q) c (fun i => hC (Sum.inl i)) ≃L[ℝ]
      BoundaryTraceSpace (p := q) d (fun i => hC (Sum.inr i)))
    (hD : ∀ f i, (boundaryTraceCoordinatesL (p := q) d (fun i => hC (Sum.inr i)) (D f) i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow]
      (boundaryTraceCoordinatesL (p := q) c (fun i => hC (Sum.inl i)) f i : ℝ → ℝ)) :
    (∀ i, (d i).innerBoundaryWindow = (c i).innerBoundaryWindow) ∧
    ∃ A : (toSobolevChartFamily c (fun i => hC (Sum.inl i))
          (fun i j => horientC (Sum.inl i) (Sum.inl j))).compatibleSubmodule (p := q) hqTop ≃L[ℝ]
        (toSobolevChartFamily d (fun i => hC (Sum.inr i))
          (fun i j => horientC (Sum.inr i) (Sum.inr j))).compatibleSubmodule (p := q) hqTop,
      (∀ u, D (surfaceBoundaryTraceL c (fun i => hC (Sum.inl i))
          (fun i j => horientC (Sum.inl i) (Sum.inl j)) hq hqTop u) =
        surfaceBoundaryTraceL d (fun i => hC (Sum.inr i))
          (fun i j => horientC (Sum.inr i) (Sum.inr j)) hq hqTop (A u)) ∧
      (∀ u, ∃ v : (toSobolevChartFamily (Sum.elim c d) hC horientC).compatibleSubmodule
          (p := q) hqTop,
        (∀ i, v.1 (Sum.inl i) = u.1 i) ∧ (∀ j, v.1 (Sum.inr j) = (A u).1 j)) := by
  subst hdc
  have hfix' : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → Φ x = x := fun x hx => hfix x hx
  have hcover' : (⋃ i, ((c i).pullbackChart Φ.toHomeomorph).innerSource) = univ :=
    pullbackChart_innerSource_cover c Φ.toHomeomorph hcover
  have hwindow (i : ι) : ((c i).pullbackChart Φ.toHomeomorph).innerBoundaryWindow =
      (c i).innerBoundaryWindow := (c i).pullbackChart_innerBoundaryWindow Φ.toHomeomorph
  obtain ⟨A, B, hB, hcommon, hcoord⟩ :=
    exists_atlasCoverTraceEquiv_preservingCoordinates (Sum.elim c _) hC horientC hq hqTop
      hcover hcover' hwindow
      (fun i => (c i).innerBoundaryOverlap_pullbackChart_eq Φ.toHomeomorph (hC (Sum.inl i)) hfix')
      (fun i => (c i).surfaceBoundaryTransition_pullbackChart_eqOn_id Φ.toHomeomorph
        (hC (Sum.inl i)) hfix')
  have hBD : B = D := by
    apply ContinuousLinearEquiv.ext
    funext f
    apply boundaryTraceCoordinatesL_injective (p := q) _ (fun i => hC (Sum.inr i))
    funext i
    apply Lp.ext
    have hAE := Filter.EventuallyEq.trans (hcoord f i).symm (hD f i).symm
    exact ae_mono (Measure.restrict_mono_set volume (hwindow i).le) hAE
  subst hBD
  exact ⟨hwindow, A, hB, hcommon⟩

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5, converse (energies).** Let `Φ` be a smooth diffeomorphism fixing `∂M`
pointwise, with `α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁` (`eq:mixgauge`,
`r ≠ 2`). Let the exponents `p ≤ q` be `2` and `r` in some order, so `q = max(2, r)`. Then in
the fixed atlas `c` and partition `ρ`, the mixed reduced energies of `(g₁, α₁, σ₁)` and
`(g₂, α₂, σ₂)` agree on the full trace space `X_q(c)`.

The atlas hypotheses concern the combined atlas `Sum.elim c d` with `d i = (c i).pullbackChart Φ`
(the original charts and their pullbacks are jointly orientation-compatible). -/
theorem surfaceMixedReducedEnergy_eq_of_mixedGauge
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (c d : ι → RelativelyCompactSurfaceChart M)
    (hdc : d = fun i => (c i).pullbackChart Φ.toHomeomorph)
    (hC : ∀ i, (Sum.elim c d i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horientC : ∀ i j, ∀ x ∈ ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source,
      0 < (fderivWithin ℝ ((Sum.elim c d i).coordinateChange (Sum.elim c d j))
        ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source x).det)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (g₁ g₂ : IntrinsicMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₁pos : ∀ x, 0 < α₁ x)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g₁.effectiveMetric r σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric r σ₂ hσ₂ hσ₂pos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) g₁)
        (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ =
      surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) g₂)
        (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ := by
  subst hdc
  let hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M := fun i => hC (Sum.inl i)
  let hd : ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M :=
    fun i => hC (Sum.inr i)
  have hαfun : α₁ = α₂ ∘ Φ := funext fun x => (hα x).symm
  obtain ⟨D, hDtrace, hDenergy, -⟩ := exists_surfaceMixedReducedEnergy_transport_of_gauge Φ c hc hd
    (fun i j => horientC (Sum.inl i) (Sum.inl j)) (fun i j => horientC (Sum.inr i) (Sum.inr j))
    hpTop hq hqTop hpq hcover hr hpType hqType g₂ g₁ α₂ σ₂ α₁ σ₁ hαfun hσ₂ hσ₁ hσ₂pos hσ₁pos
    hiso ρ hρ
  obtain ⟨-, A, hB, hcommon⟩ := mixedGauge_boundaryIdentification Φ c _ rfl hC horientC hfix hcover
    hq hqTop D hDtrace
  let ρ' := ρ.pullbackSurface Φ
  have hρ' : ρ'.IsSubordinate (fun i => ((c i).pullbackChart Φ.toHomeomorph).source) := by
    simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using
      ρ.pullbackSurface_isSubordinate Φ hρ
  have hα₁' : ∀ s, Continuous (mixedWeight α₁ σ₁ s) := mixedWeight_continuous hα₁ hσ₁
  have hα₁nn : ∀ s x, 0 ≤ mixedWeight α₁ σ₁ s x := fun s x =>
    (mixedWeight_pos hα₁pos hσ₁pos s x).le
  have hatlas := mg_surfaceMixedReducedEnergy_eq_of_coverEquiv (Sum.elim c _) hC horientC
    hp hpTop hq hqTop hpq (SurfaceMetricInCharts.ofIntrinsic (Sum.elim c _) hC g₁)
    (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) (hα₁' _) (hα₁' _)
    (hα₁nn _) (hα₁nn _) ρ ρ' hρ hρ' A D hB hcommon
  funext f
  exact (hatlas f).symm.trans (hDenergy f)

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5, converse (boundary maps).** Under `eq:mixgauge`, the mixed boundary maps
(derivatives of the mixed reduced energies, `D 𝓔^mix = 𝓛^mix`) of `(g₁, α₁, σ₁)` and
`(g₂, α₂, σ₂)` coincide on the full trace space `X_q(c)`, `q = max(2, r)`, for the same atlas
and partition. -/
theorem surfaceMixedCurrent_eq_of_mixedGauge
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (c d : ι → RelativelyCompactSurfaceChart M)
    (hdc : d = fun i => (c i).pullbackChart Φ.toHomeomorph)
    (hC : ∀ i, (Sum.elim c d i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horientC : ∀ i j, ∀ x ∈ ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source,
      0 < (fderivWithin ℝ ((Sum.elim c d i).coordinateChange (Sum.elim c d j))
        ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source x).det)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (g₁ g₂ : IntrinsicMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₁pos : ∀ x, 0 < α₁ x)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g₁.effectiveMetric r σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric r σ₂ hσ₂ hσ₂pos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) g₁)
        (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) =
      fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) g₂)
        (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) := by
  rw [surfaceMixedReducedEnergy_eq_of_mixedGauge Φ c d hdc hC horientC hfix hcover hp hpTop hq
    hqTop hpq hr hpType hqType g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₁pos hσ₁ hσ₂ hσ₁pos hσ₂pos hα hiso ρ hρ]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5, converse (weak currents).** Any weak mixed currents `Λ₁, Λ₂` on the full
trace space `X_q(c)` — boundary maps with `HasFDerivAt 𝓔^mix_k (Λ_k f) f` for every `f`, as
produced by `exists_surfaceMixedCurrent` — coincide under `eq:mixgauge`. -/
theorem surfaceMixedCurrent_unique_eq_of_mixedGauge
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (c d : ι → RelativelyCompactSurfaceChart M)
    (hdc : d = fun i => (c i).pullbackChart Φ.toHomeomorph)
    (hC : ∀ i, (Sum.elim c d i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horientC : ∀ i j, ∀ x ∈ ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source,
      0 < (fderivWithin ℝ ((Sum.elim c d i).coordinateChange (Sum.elim c d j))
        ((Sum.elim c d i).coordinateChange (Sum.elim c d j)).source x).det)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (g₁ g₂ : IntrinsicMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₁pos : ∀ x, 0 < α₁ x)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g₁.effectiveMetric r σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric r σ₂ hσ₂ hσ₂pos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (Λ₁ Λ₂ : BoundaryTraceSpace (p := q) c (fun i => hC (Sum.inl i)) →
      BoundaryTraceSpace (p := q) c (fun i => hC (Sum.inl i)) →L[ℝ] ℝ)
    (h₁ : ∀ f, HasFDerivAt (surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) g₁)
        (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) (Λ₁ f) f)
    (h₂ : ∀ f, HasFDerivAt (surfaceMixedReducedEnergy hpTop hq hqTop hpq c (fun i => hC (Sum.inl i))
        (fun i j => horientC (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c (fun i => hC (Sum.inl i)) g₂)
        (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) (Λ₂ f) f) :
    Λ₁ = Λ₂ := by
  have hE := surfaceMixedReducedEnergy_eq_of_mixedGauge Φ c d hdc hC horientC hfix hcover hp hpTop
    hq hqTop hpq hr hpType hqType g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₁pos hσ₁ hσ₂ hσ₁pos hσ₂pos hα hiso ρ hρ
  funext f
  rw [hE] at h₁
  exact (h₁ f).unique (h₂ f)

end Gauge

end PLaplaceGenus

#print axioms PLaplaceGenus.mg_surfaceBulk_eq_metricFlux
#print axioms PLaplaceGenus.mg_surfaceBulk_eq_of_commonSection
#print axioms PLaplaceGenus.mg_surfaceMixedReducedEnergy_eq_of_coverEquiv
#print axioms PLaplaceGenus.mixedGauge_boundaryIdentification
#print axioms PLaplaceGenus.surfaceMixedReducedEnergy_eq_of_mixedGauge
#print axioms PLaplaceGenus.surfaceMixedCurrent_eq_of_mixedGauge
#print axioms PLaplaceGenus.surfaceMixedCurrent_unique_eq_of_mixedGauge
