import Proof.Glue.G17Main
import SurfaceBoundaryCoverEquivalence
import SurfaceCommonCoverFlux
import MixedGaugeConverse

/-!
# Theorem 1.7: transport of the analytic clauses

* `Transport17.eulerChar_congr` / `forall_of_exists_eulerChar`: the Euler characteristic does
  not depend on the `FiniteCWType` witness, so `hA` of `theorem_1_7_of_analyticClauses`
  follows from the clauses for one witness (remaining lemma 4).
* `Transport17.Clauses`, `CD`, `NC`: an abstract form of `AnalyticClauses17` in terms of a
  section space `V`, a trace map `T`, a reduced energy `E`, a bulk energy and a representation
  relation; `analyticClauses17_eq` identifies the two (`rfl`).
* `Transport17.clauses_transport`: the abstract clauses transfer along an equivalence of the
  section spaces and a continuous linear equivalence of the trace spaces compatible with `T`,
  `E`, the bulk energies and the representation relations.
* `Transport17.presentationInvariance17` (remaining lemma 1): within one `ChartedSpace`
  instance, the clauses for an admissible oriented covering family `(c, ρ)` imply those for
  `(c', ρ')` whenever `Sum.elim c c'` is oriented (same metric, weight, curves, densities).
  The correspondence comes from the checked `exists_atlasCoverTraceEquiv` (common sections),
  `metricFluxIntegral_eq_of_commonSections` and `mg_surfaceBulk_eq_metricFlux`; the value step
  is that of `reconstructionCross_value_of_cover` (`ReconstructionCrossAtlasCore`, not built in
  this environment), reproduced here as `value_of_cover`.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace PLaplaceGenus.Transport17

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

/-! ## Lemma 4: the Euler characteristic does not depend on the witness -/

theorem eulerChar_congr {M : Type} [TopologicalSpace M] (h₁ h₂ : FiniteCWType M) :
    @eulerChar M _ h₁ = @eulerChar M _ h₂ :=
  -- `FiniteCWType` is a `Prop`; independently, both sides are the alternating sum of the
  -- rational singular Betti numbers (`eulerChar_eq_finsum_finrank_singularHomology`).
  rfl

/-- Any property of the Euler characteristic holding for one witness holds for all. -/
theorem forall_of_exists_eulerChar {M : Type} [TopologicalSpace M] (P : ℤ → Prop)
    (h : ∃ hCW : FiniteCWType M, P (@eulerChar M _ hCW)) :
    ∀ hCW : FiniteCWType M, P (@eulerChar M _ hCW) := by
  obtain ⟨h₀, hP⟩ := h
  intro hCW
  rwa [eulerChar_congr hCW h₀]

/-! ## Abstract form of the clauses -/

section Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  {κ : Type} [Fintype κ] (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ)

/-- The current-density relation, for an abstract trace map `T` and reduced energy `E`. -/
def CD {V X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : V → X) (E : X → ℝ)
    (Rep : V → (M → ℝ) → Prop) (F : M → ℝ) (J : κ → ℝ → ℝ) : Prop :=
  (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
    ∃ zF : V, Rep zF F ∧ ∀ (K : M → ℝ) (zK : V), ContMDiff HS 𝓘(ℝ, ℝ) ∞ K → Rep zK K →
      fderiv ℝ E (T zF) (T zK) = ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * J k t * dens k t

/-- The noncriticality relation, for an abstract trace map and bulk energy. -/
def NC {V X : Type*} (T : V → X) (bulk : V → ℝ) (Rep : V → (M → ℝ) → Prop)
    (F : M → ℝ) : Prop :=
  ∃ (zF u : V) (U : M → ℝ), Rep zF F ∧ T u = T zF ∧
    (∀ w : V, T w = T zF → bulk u ≤ bulk w) ∧
    ContMDiff HS 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv HS 𝓘(ℝ, ℝ) U x ≠ 0) ∧ Rep u U

/-- The four clauses, for abstract current-density and noncriticality relations. -/
def Clauses (CDp : (M → ℝ) → (κ → ℝ → ℝ) → Prop) (NCp : (M → ℝ) → Prop) (χ : ℤ) : Prop :=
  let Smooth : (M → ℝ) → Prop := fun F => ContMDiff HS 𝓘(ℝ, ℝ) ∞ F
  let tangential : (M → ℝ) → κ → ℝ → ℝ := fun F k t => deriv (fun s => F (γ k s)) t / dens k t
  let Defined : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
    ∀ k t, (J k t, tangential F k t) ≠ (0, 0)
  let ArgumentLift : (M → ℝ) → (κ → ℝ → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J θ =>
    ∀ k, Continuous (θ k) ∧ ∀ t,
      (⟨J k t, tangential F k t⟩ : ℂ) =
        (‖(⟨J k t, tangential F k t⟩ : ℂ)‖ : ℂ) * Complex.exp ((θ k t : ℂ) * Complex.I)
  let wind : (κ → ℝ → ℝ) → ℝ := fun θ => ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi)
  (∀ F, Smooth F → ∃! J, CDp F J) ∧
  (∃ F J θ, Smooth F ∧ CDp F J ∧ Defined F J ∧ ArgumentLift F J θ ∧ wind θ = -χ) ∧
  (∀ F J θ, Smooth F → CDp F J → Defined F J → ArgumentLift F J θ →
    wind θ ≤ -χ ∧ (wind θ = -χ ↔ NCp F)) ∧
  (∀ F J, Smooth F → CDp F J → NCp F → Defined F J)

theorem clauses_congr {CDp CDp' : (M → ℝ) → (κ → ℝ → ℝ) → Prop} {NCp NCp' : (M → ℝ) → Prop}
    (h₁ : ∀ F J, CDp F J ↔ CDp' F J) (h₂ : ∀ F, NCp F ↔ NCp' F) (χ : ℤ) :
    Clauses γ dens CDp NCp χ → Clauses γ dens CDp' NCp' χ := by
  obtain rfl : CDp = CDp' := funext fun F => funext fun J => propext (h₁ F J)
  obtain rfl : NCp = NCp' := funext fun F => propext (h₂ F)
  exact id

variable {V V' X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']

/-- Compatibility data between two abstract presentations. -/
structure Compat (T : V → X) (T' : V' → X') (E : X → ℝ) (E' : X' → ℝ)
    (bulk : V → ℝ) (bulk' : V' → ℝ) (Rep : V → (M → ℝ) → Prop)
    (Rep' : V' → (M → ℝ) → Prop) where
  A : V ≃ V'
  B : X ≃L[ℝ] X'
  hT : ∀ u, T' (A u) = B (T u)
  hE : ∀ f, E' (B f) = E f
  hbulk : ∀ u, bulk' (A u) = bulk u
  hRep : ∀ u F, Rep' (A u) F ↔ Rep u F

variable {T : V → X} {T' : V' → X'} {E : X → ℝ} {E' : X' → ℝ} {bulk : V → ℝ} {bulk' : V' → ℝ}
  {Rep : V → (M → ℝ) → Prop} {Rep' : V' → (M → ℝ) → Prop}

/-- The inverse compatibility data. -/
def Compat.symm (C : Compat T T' E E' bulk bulk' Rep Rep') :
    Compat T' T E' E bulk' bulk Rep' Rep where
  A := C.A.symm
  B := C.B.symm
  hT u' := by
    have h := C.hT (C.A.symm u')
    rw [C.A.apply_symm_apply] at h
    rw [h, C.B.symm_apply_apply]
  hE f' := by
    have h := C.hE (C.B.symm f')
    rw [C.B.apply_symm_apply] at h
    exact h.symm
  hbulk u' := by
    have h := C.hbulk (C.A.symm u')
    rw [C.A.apply_symm_apply] at h
    exact h.symm
  hRep u' F := by
    have h := C.hRep (C.A.symm u') F
    rw [C.A.apply_symm_apply] at h
    exact h.symm

/-- The derivative of a reduced energy read through a trace isomorphism. -/
theorem fderiv_apply_of_comp (E : X → ℝ) (E' : X' → ℝ) (B : X ≃L[ℝ] X')
    (hE : ∀ f, E' (B f) = E f) (x y : X) : fderiv ℝ E' (B x) (B y) = fderiv ℝ E x y := by
  have hE' : E' = E ∘ B.symm := funext fun f => by
    have h := hE (B.symm f)
    rw [B.apply_symm_apply] at h
    exact h
  subst hE'
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  change fderiv ℝ E (B.symm (B x)) (B.symm (B y)) = _
  rw [B.symm_apply_apply, B.symm_apply_apply]

theorem Compat.cd (C : Compat T T' E E' bulk bulk' Rep Rep') (F : M → ℝ) (J : κ → ℝ → ℝ) :
    CD γ dens T E Rep F J → CD γ dens T' E' Rep' F J := by
  rintro ⟨h₁, h₂, zF, hzF, hK⟩
  refine ⟨h₁, h₂, C.A zF, (C.hRep _ _).2 hzF, fun K zK hKs hzK => ?_⟩
  obtain ⟨z₀, rfl⟩ := C.A.surjective zK
  rw [C.hT, C.hT, fderiv_apply_of_comp E E' C.B C.hE]
  exact hK K z₀ hKs ((C.hRep _ _).1 hzK)

theorem Compat.nc (C : Compat T T' E E' bulk bulk' Rep Rep') (F : M → ℝ) :
    NC T bulk Rep F → NC T' bulk' Rep' F := by
  rintro ⟨zF, u, U, h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine ⟨C.A zF, C.A u, U, (C.hRep _ _).2 h₁, by rw [C.hT, C.hT, h₂], fun w hw => ?_, h₄, h₅,
    (C.hRep _ _).2 h₆⟩
  obtain ⟨w₀, rfl⟩ := C.A.surjective w
  rw [C.hT, C.hT] at hw
  rw [C.hbulk, C.hbulk]
  exact h₃ w₀ (C.B.injective hw)

/-- **Abstract transport of the clauses.** -/
theorem clauses_transport (C : Compat T T' E E' bulk bulk' Rep Rep') (χ : ℤ) :
    Clauses γ dens (CD γ dens T E Rep) (NC T bulk Rep) χ →
      Clauses γ dens (CD γ dens T' E' Rep') (NC T' bulk' Rep') χ :=
  clauses_congr γ dens (fun F J => ⟨C.cd γ dens F J, C.symm.cd γ dens F J⟩)
    (fun F => ⟨C.nc F, C.symm.nc F⟩) χ

end Abstract

/-! ## The concrete clauses are the abstract ones -/

section Concrete

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]

/-- The representation relation of `AnalyticClauses17`. -/
def Rep (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) :
    SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hpTop →
      (M → ℝ) → Prop := fun z F =>
  ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
    F ∘ (c i).coordinates.symm

theorem analyticClauses17_eq
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) (χ : ℤ) :
    AnalyticClauses17 c hc horient hp hpTop g σ ρ hρ γ dens χ =
      Clauses γ dens
        (CD γ dens (surfaceBoundaryTraceL c hc horient hp hpTop)
          (surfaceReducedEnergy hp hpTop c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ)
          (Rep c hc horient hpTop))
        (NC (surfaceBoundaryTraceL c hc horient hp hpTop)
          (surfaceBulk hpTop c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ)
          (Rep c hc horient hpTop)) χ :=
  rfl

end Concrete

/-! ## Lemma 1: presentation invariance within one instance -/

section Cross

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]

set_option maxHeartbeats 2000000 in
/-- A compatible section whose values in a covering subfamily of charts read `F` reads `F` in
every chart (the argument of `reconstructionCross_value_of_cover`). -/
theorem value_of_cover {τ σ : Type*} [Finite σ]
    (c : τ → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (k : σ → τ) (hcover : (⋃ s, (c (k s)).source) = univ)
    (v : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) (F : M → ℝ)
    (hval : ∀ s, (W1p.value (v.1 (k s)) : ChartPlane → ℝ) =ᵐ[volume.restrict (c (k s)).domain]
      F ∘ (c (k s)).coordinates.symm) (i : τ) :
    (W1p.value (v.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F ∘ (c i).coordinates.symm := by
  let a := toSobolevChartFamily c hc horient
  have hloc (s : σ) : ∀ᵐ q ∂volume.restrict (a.overlapSource i (k s) : Set ChartPlane),
      W1p.value (v.1 i) q = F ((c i).coordinates.symm q) := by
    have hcomp := a.value_overlap_of_compatible hpTop v.1 v.2 i (k s)
    have htgt := (a.transition i (k s)).ae_comp
      (ae_mono (Measure.restrict_mono_set volume (a.target_le i (k s))) (hval s))
    filter_upwards [hcomp, htgt, ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (a.overlapSource i (k s)).isOpen.measurableSet] with q hq hq' ho
    change W1p.value (v.1 (k s)) ((c i).coordinateChange (c (k s)) q) =
      F ((c (k s)).coordinates.symm ((c i).coordinateChange (c (k s)) q)) at hq'
    change W1p.value (v.1 i) q = W1p.value (v.1 (k s)) ((c i).coordinateChange (c (k s)) q) at hq
    rw [symm_coordinateChange_eq ho] at hq'
    exact hq.trans hq'
  have hU : ∀ᵐ q ∂volume.restrict (⋃ s, (a.overlapSource i (k s) : Set ChartPlane)),
      W1p.value (v.1 i) q = F ((c i).coordinates.symm q) :=
    (ae_restrict_iUnion_iff _ _).2 hloc
  refine ae_restrict_of_ae_restrict_of_subset ?_ hU
  intro q hq
  have hq' : q ∈ ((c i).domain : Set ChartPlane) := hq
  rw [← (c i).coordinates_image_source_interior (hc i)] at hq'
  obtain ⟨x, ⟨hxi, hint⟩, rfl⟩ := hq'
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover ▸ mem_univ x : x ∈ ⋃ s, (c (k s)).source)
  exact mem_iUnion.mpr ⟨s, ⟨x, ⟨⟨hxi, hs⟩, hint⟩, rfl⟩⟩

theorem source_cover_of_inner {τ : Type*} (c : τ → RelativelyCompactSurfaceChart M)
    (h : (⋃ i, (c i).innerSource) = univ) : (⋃ i, (c i).source) = univ := by
  refine eq_univ_of_univ_subset ?_
  intro x _
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
  exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩

end Cross

/-- The orientation condition on a family of charts (as in `theorem_1_7`). -/
def OrientedFamily {M ι : Type} [TopologicalSpace M] [ChartedSpace H M]
    (c : ι → RelativelyCompactSurfaceChart M) : Prop :=
  ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det

/-- **Presentation invariance** (same instance). For two admissible oriented covering families
whose cross transitions are also orientation preserving, the analytic clauses for one family
imply those for the other, for the same metric, weight, boundary curves and densities. -/
def PresentationInvariance17 (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] : Prop :=
  ∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : OrientedFamily c) (_hcover : (⋃ i, (c i).innerSource) = univ)
    (c' : ι' → RelativelyCompactSurfaceChart M) (hc' : ∀ i, (c' i).chart ∈ atlas H M)
    (horient' : OrientedFamily c') (_hcover' : (⋃ i, (c' i).innerSource) = univ)
    (_hcross : OrientedFamily (Sum.elim c c'))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (_hσ : ContMDiff HS 𝓘(ℝ, ℝ) ∞ σ) (_hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (ρ' : SmoothPartitionOfUnity ι' HS M univ) (hρ' : ρ'.IsSubordinate (fun i => (c' i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) (χ : ℤ),
    AnalyticClauses17 c hc horient hp hpTop g σ ρ hρ γ dens χ →
      AnalyticClauses17 c' hc' horient' hp hpTop g σ ρ' hρ' γ dens χ

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Lemma 1 (presentation invariance).** -/
theorem presentationInvariance17 (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] : PresentationInvariance17 M := by
  intro ι ι' _ _ c hc horient hcover c' hc' horient' hcover' hcross p _ hp hpTop g σ hσ hσpos
    ρ hρ ρ' hρ' κ _ γ dens χ h
  have hK : ∀ i, (Sum.elim c c' i).chart ∈ atlas H M := by
    rintro (i | j)
    · exact hc i
    · exact hc' j
  obtain ⟨A, B, hB, hcommon⟩ :=
    exists_atlasCoverTraceEquiv (Sum.elim c c') hK hcross hp hpTop hcover hcover'
  have hsrcL := source_cover_of_inner c hcover
  have hsrcR := source_cover_of_inner c' hcover'
  have hσc : Continuous σ := hσ.continuous
  have hσnn : ∀ x, 0 ≤ σ x := fun x => (hσpos x).le
  let gK := SurfaceMetricInCharts.ofIntrinsic (Sum.elim c c') hK g.toContinuousRiemannianMetric
  let bulk := surfaceBulk hpTop c hc horient
    (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ
  let bulk' := surfaceBulk hpTop c' hc' horient'
    (SurfaceMetricInCharts.ofIntrinsic c' hc' g.toContinuousRiemannianMetric) σ ρ' hρ'
  have hbulk (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
      bulk' (A u) = bulk u := by
    obtain ⟨v, hvl, hvr⟩ := hcommon u
    have h := metricFluxIntegral_eq_of_commonSections (Sum.elim c c') hK hcross hpTop hp gK σ
      hσc hσnn ρ ρ' hρ hρ' u u (A u) (A u) v v hvl hvl hvr hvr
    change surfaceBulk hpTop c' hc' horient' (gK.restrict Sum.inr) σ ρ' hρ' (A u) =
      surfaceBulk hpTop c hc horient (gK.restrict Sum.inl) σ ρ hρ u
    rw [mg_surfaceBulk_eq_metricFlux c hc horient hp hpTop,
      mg_surfaceBulk_eq_metricFlux c' hc' horient' hp hpTop]
    exact (congrArg (fun t : ℝ => t / p.toReal) h).symm
  have hE (f : BoundaryTraceSpace (p := p) c hc) :
      surfaceReducedEnergy hp hpTop c' hc' horient'
          (SurfaceMetricInCharts.ofIntrinsic c' hc' g.toContinuousRiemannianMetric) σ ρ' hρ'
          (B f) =
        surfaceReducedEnergy hp hpTop c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ f := by
    change sInf (bulk' '' {v | surfaceBoundaryTraceL c' hc' horient' hp hpTop v = B f}) =
      sInf (bulk '' {u | surfaceBoundaryTraceL c hc horient hp hpTop u = f})
    congr 1
    ext s
    constructor
    · rintro ⟨v, hv, hvs⟩
      obtain ⟨u, rfl⟩ := A.surjective v
      exact ⟨u, B.injective ((hB u).trans hv), (hbulk u).symm.trans hvs⟩
    · rintro ⟨u, hu, hus⟩
      exact ⟨A u, (hB u).symm.trans (congrArg B hu), (hbulk u).trans hus⟩
  have hRep (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) (F : M → ℝ) :
      Rep c' hc' horient' hpTop (A u) F ↔ Rep c hc horient hpTop u F := by
    obtain ⟨v, hvl, hvr⟩ := hcommon u
    constructor
    · intro h' i
      have hv := value_of_cover (Sum.elim c c') hK hcross hpTop Sum.inr hsrcR v F
        (fun j => by rw [hvr j]; exact h' j) (Sum.inl i)
      rw [hvl i] at hv
      exact hv
    · intro h' j
      have hv := value_of_cover (Sum.elim c c') hK hcross hpTop Sum.inl hsrcL v F
        (fun i => by rw [hvl i]; exact h' i) (Sum.inr j)
      rw [hvr j] at hv
      exact hv
  let C : Compat (M := M)
      (⇑(surfaceBoundaryTraceL c hc horient hp hpTop))
      (⇑(surfaceBoundaryTraceL c' hc' horient' hp hpTop))
      (surfaceReducedEnergy hp hpTop c hc horient
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ)
      (surfaceReducedEnergy hp hpTop c' hc' horient'
        (SurfaceMetricInCharts.ofIntrinsic c' hc' g.toContinuousRiemannianMetric) σ ρ' hρ')
      bulk bulk' (Rep c hc horient hpTop) (Rep c' hc' horient' hpTop) :=
    { A := A.toEquiv
      B := B
      hT := fun u => (hB u).symm
      hE := hE
      hbulk := hbulk
      hRep := hRep }
  rw [analyticClauses17_eq] at h ⊢
  exact clauses_transport γ dens C χ h

end PLaplaceGenus.Transport17

#print axioms PLaplaceGenus.Transport17.eulerChar_congr
#print axioms PLaplaceGenus.Transport17.forall_of_exists_eulerChar
#print axioms PLaplaceGenus.Transport17.clauses_transport
#print axioms PLaplaceGenus.Transport17.analyticClauses17_eq
#print axioms PLaplaceGenus.Transport17.presentationInvariance17
