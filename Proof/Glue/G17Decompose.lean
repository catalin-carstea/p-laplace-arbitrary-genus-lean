import Proof.Glue.G17Reduce
import Proof.Glue.G17Presentation
import Proof.Glue.ImmersionConformal

/-!
# Theorem 1.7: reduction of `CoOrientedClauses17` to three closed premises

The last open premise `CoOrientedClauses17 c hp hpTop g σ γ dens` of
`theorem_1_7_of_coOrientedClauses` is reduced to three closed statements:

* `PhaseSign17` (chart calculus): a smooth immersion `k'` that is positive in the reference
  charts `c` is positive in every preferred chart of a presentation whose preferred charts are
  positive for another smooth `k` that is also positive in the charts `c`.
* `EndpointPremise17` (lemma 3, endpoint to clauses, in ONE instance): if the ambient preferred
  charts are positive for a conformal phase `k = φ ∘ jU` of `g` that is positive in the reference
  charts, then the clauses hold in a co-oriented family.  (This is the place where
  `Data.exists_canonicalMeasuredMaximum_of_conformalPhase_covered` (G17Endpoint) is used.)
* `InstanceInvariance17` (lemma 2): the co-oriented clauses in a presentation `b` with the same
  maximal atlas (and atlas containing the reference charts), for the transported metric
  `surfaceAtlasMetric hMax g`, give the co-oriented clauses in the original presentation.

`coOrientedClauses17_of_premises` performs the presentation change
(`Presentation17.exists_surfacePositivePreferredMaxAtlas_of_developing`), the conformal phase
in both presentations (`ImmersionGlue.exists_conformalPhase_of_orientedAtlas`) and the
transport of the hypotheses of Theorem 1.7 to the new presentation.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus.Decompose17

open RelativelyCompactSurfaceChart Transport17 SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ, ℝ)

/-! ## The three premises -/

/-- **Premise P4 (sign of the phase in the preferred charts).** -/
def PhaseSign17 : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]
    {ι : Type} (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas H M) (_hcover : (⋃ i, (c i).innerSource) = univ)
    (k k' : M → E) (_hk : ContMDiff HS IA ∞ k) (_hk' : ContMDiff HS IA ∞ k')
    (_hImm' : ∀ x, Injective (mfderiv HS IA k' x))
    (_hRef : ∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k ∘ (c i).coordinates.symm) q).det)
    (_hRef' : ∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k' ∘ (c i).coordinates.symm) q).det)
    (_hPref : ∀ y q, q ∈ (extChartAt HS y).target →
      0 < (fderivWithin ℝ (k ∘ (extChartAt HS y).symm) (extChartAt HS y).target q).det),
    ∀ y q, q ∈ (extChartAt HS y).target →
      0 < (fderivWithin ℝ (k' ∘ (extChartAt HS y).symm) (extChartAt HS y).target q).det

/-- **Premise P3 (lemma 3: endpoint to clauses, one instance).** -/
def EndpointPremise17 : Prop :=
  ∀ {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas H M) (_horient : OrientedFamily c)
    (_hcover : (⋃ i, (c i).innerSource) = univ)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (_hσ : ContMDiff HS IR ∞ σ) (_hσpos : ∀ x, 0 < σ x)
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (_hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) HS ∞ (γ k))
    (_hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (_hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (_hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (_hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (_hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => (c i).coordinates (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (_hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (_hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (_hdenspos : ∀ k t, 0 < dens k t)
    (d : Data M) (U : Opens d.Space) (hU : range d.inclusion ⊆ U) (φ : U → E)
    (logFactor : U → ℝ)
    (_hφ : ContMDiff IA IA ∞ φ) (_hImm : ∀ y, Injective (mfderiv IA IA φ y))
    (_hlog : ContMDiff IA IR ∞ logFactor)
    (_hk : ContMDiff HS IA ∞ (φ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)))
    (_hRef : ∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ
        ((φ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) ∘
          (c i).coordinates.symm) q).det)
    (_hMetric : ∀ x (v w : TangentSpace HS x), g.toContinuousRiemannianMetric.inner x v w =
        Real.exp (2 * logFactor ⟨d.inclusion x, hU (mem_range_self x)⟩) *
          @inner ℝ E _
            (mfderiv HS IA (φ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) x v)
            (mfderiv HS IA (φ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) x w))
    (_hPref : ∀ y q, q ∈ (extChartAt HS y).target →
      0 < (fderivWithin ℝ ((φ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) ∘
        (extChartAt HS y).symm) (extChartAt HS y).target q).det),
    CoOrientedClauses17 c hp hpTop g σ γ dens

/-- **Premise P2 (lemma 2: instance invariance).** -/
def InstanceInvariance17 : Prop :=
  ∀ {M ι : Type} [top : TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [a : ChartedSpace H M] [ha : IsManifold HS ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas H M) (_horient : OrientedFamily c)
    (_hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (_hσ : ContMDiff HS IR ∞ σ) (_hσpos : ∀ x, 0 < σ x)
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ)
    (b : ChartedSpace H M) (hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b)
    (hMax : @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top a =
      @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top b)
    (_hab : @atlas H _ M top a ⊆ @atlas H _ M top b),
    (letI := b; letI := hb
      CoOrientedClauses17 c hp hpTop (@surfaceAtlasMetric M top a b ha hb hMax g) σ γ dens) →
    (letI := a; letI := ha; CoOrientedClauses17 c hp hpTop g σ γ dens)

/-! ## The reduction -/

section OneInstance

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [inst : ChartedSpace H M] [hinst : IsManifold HS ∞ M] [Fintype ι]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A conformal phase of a Riemannian metric is an immersion. -/
theorem injective_mfderiv_of_conformal
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (k : M → E) (lf : M → ℝ)
    (hMetric : ∀ x (v w : TangentSpace HS x), g.toContinuousRiemannianMetric.inner x v w =
      Real.exp (2 * lf x) * @inner ℝ E _ (mfderiv HS IA k x v) (mfderiv HS IA k x w))
    (x : M) : Injective (mfderiv HS IA k x) := by
  refine (injective_iff_map_eq_zero (mfderiv HS IA k x)).2 fun v hv => ?_
  by_contra hne
  have hpos := g.toContinuousRiemannianMetric.pos x v hne
  have h0 : (mfderiv HS IA k x) v = 0 := hv
  rw [hMetric x v v, h0] at hpos
  change 0 < Real.exp (2 * lf x) * @inner ℝ E _ (0 : E) (0 : E) at hpos
  simp at hpos

/-- The reduction inside one presentation whose preferred charts are positive for a smooth
`k` that is positive in the reference charts. -/
theorem coOrientedClauses17_of_positivePresentation
    (h3 : EndpointPremise17) (h4 : PhaseSign17)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M) (horient : OrientedFamily c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff HS IR ∞ σ) (hσpos : ∀ x, 0 < σ x)
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) HS ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => (c i).coordinates (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t)
    (k : M → E) (hk : ContMDiff HS IA ∞ k)
    (hRef : ∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k ∘ (c i).coordinates.symm) q).det)
    (hPref : ∀ y q, q ∈ (extChartAt HS y).target →
      0 < (fderivWithin ℝ (k ∘ (extChartAt HS y).symm) (extChartAt HS y).target q).det) :
    CoOrientedClauses17 c hp hpTop g σ γ dens := by
  have : Nonempty ((𝓡∂ 2).boundary M) := hbd.to_subtype
  obtain ⟨d⟩ := SurfaceExtension.nonempty_data (M := M)
  obtain ⟨U, hU, φ, lf, hφ, hImm, hlf, hk', hRef', hMetric'⟩ :=
    ImmersionGlue.exists_conformalPhase_of_orientedAtlas hc horient hcover g d
  have hImm' := injective_mfderiv_of_conformal g _ _ hMetric'
  have hPref' := h4 c hc hcover k _ hk hk' hImm' hRef hRef' hPref
  exact h3 c hc horient hcover hbd hp hpTop g σ hσ hσpos γ hγ hγperiodic hγboundary hγinj
    hγcover hγpositive dens hdens hdensperiodic hdenspos d U hU φ lf hφ hImm hlf hk' hRef'
    hMetric' hPref'

end OneInstance


section TwoInstances

variable {M ι : Type} [top : TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [a : ChartedSpace H M] [ha : IsManifold HS ∞ M] [Fintype ι]

set_option maxHeartbeats 8000000 in
/-- **Reduction.** `CoOrientedClauses17` from the three premises and the hypotheses of
Theorem 1.7 (only those used). -/
theorem coOrientedClauses17_of_premises
    (h2 : InstanceInvariance17) (h3 : EndpointPremise17) (h4 : PhaseSign17)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M) (horient : OrientedFamily c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff HS IR ∞ σ) (hσpos : ∀ x, 0 < σ x)
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) HS ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => (c i).coordinates (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t) :
    CoOrientedClauses17 c hp hpTop g σ γ dens := by
  have : Nonempty ((𝓡∂ 2).boundary M) := hbd.to_subtype
  obtain ⟨d⟩ := SurfaceExtension.nonempty_data (M := M)
  obtain ⟨U, hU, φ, lf, hφ, hImm, hlf, hk, hRef, hMetric⟩ :=
    ImmersionGlue.exists_conformalPhase_of_orientedAtlas hc horient hcover g d
  have hkImm := injective_mfderiv_of_conformal g _ _ hMetric
  obtain ⟨b, hb, hAtl, hMaxb, hPrefb⟩ :=
    Presentation17.exists_surfacePositivePreferredMaxAtlas_of_developing _ hk hkImm
  have hMax : @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top a =
      @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top b := hMaxb.symm
  have hab : @atlas H _ M top a ⊆ @atlas H _ M top b := by
    intro e he
    rw [hAtl]
    exact @IsManifold.subset_maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top a ha e he
  have hBd := @boundary_eq_of_surfaceMaximalAtlas_eq M top a b ha hb hMax
  have hidab := @contMDiff_surfaceAtlasIdentity M top a b ha hb hMax
  have hidba := @contMDiff_surfaceAtlasIdentity M top b a hb ha hMax.symm
  refine @h2 M ι top _ _ _ a ha _ c hc horient hcover p _ hp hpTop g σ hσ hσpos κ _ γ dens b hb hMax
    hab ?_
  have hσb := @ContMDiff.comp ℝ _ E _ _ H _ HS M top E _ _ H _ HS M top ℝ _ _ ℝ _ IR ℝ _
    b a inferInstance id ∞ σ hσ hidba
  have hkb := @ContMDiff.comp ℝ _ E _ _ H _ HS M top E _ _ H _ HS M top E _ _ E _ IA E _
    b a inferInstance id ∞ _ hk hidba
  have hγb : ∀ k, @ContMDiff ℝ _ ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ inferInstance E _ _ H _ HS M top b ∞ (γ k) :=
    fun k => @ContMDiff.comp ℝ _ ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ E _ _ H _ HS M top E _ _ H _ HS M top
      inferInstance a b (γ k) ∞ id hidab (hγ k)
  have hbdb : (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ HS M top b).Nonempty := hBd ▸ hbd
  have hγboundaryb : ∀ k t, γ k t ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ HS M top b :=
    fun k t => hBd ▸ hγboundary k t
  have hγcoverb : ∀ y ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ HS M top b, ∃ k t, γ k t = y :=
    fun y hy => hγcover y (hBd ▸ hy)
  exact @coOrientedClauses17_of_positivePresentation M ι top _ _ _ b hb _ h3 h4 c
    (fun i => hab (hc i)) horient hcover hbdb p _ hp hpTop
    (@surfaceAtlasMetric M top a b ha hb hMax g) σ hσb hσpos κ _ γ hγb hγperiodic hγboundaryb
    hγinj hγcoverb hγpositive dens hdens hdensperiodic hdenspos _ hkb hRef hPrefb

end TwoInstances

end PLaplaceGenus.Decompose17

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option linter.unusedVariables false in
/-- Revised `theorem_1_7` (verbatim), conditional only on the three closed premises. -/
theorem theorem_1_7_of_premises
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => (c i).coordinates (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t)
    (h2 : Decompose17.InstanceInvariance17) (h3 : Decompose17.EndpointPremise17)
    (h4 : Decompose17.PhaseSign17) :
    let A := toSobolevChartFamily c hc horient
    let V := SobolevChartFamily.compatibleSubmodule (p := p) A hpTop
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let E := surfaceReducedEnergy hp hpTop c hc horient g₀ σ ρ hρ
    let bulk := surfaceBulk hpTop c hc horient g₀ σ ρ hρ
    let Smooth : (M → ℝ) → Prop := fun F => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
    let Represents : V → (M → ℝ) → Prop := fun z F =>
      ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i] F ∘ (c i).coordinates.symm
    let CurrentDensity : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
      ∃ zF : V, Represents zF F ∧ ∀ (K : M → ℝ) (zK : V), Smooth K → Represents zK K →
        fderiv ℝ E (T zF) (T zK) = ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * J k t * dens k t
    let tangential : (M → ℝ) → κ → ℝ → ℝ := fun F k t => deriv (fun s => F (γ k s)) t / dens k t
    let Defined : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      ∀ k t, (J k t, tangential F k t) ≠ (0, 0)
    let ArgumentLift : (M → ℝ) → (κ → ℝ → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J θ =>
      ∀ k, Continuous (θ k) ∧ ∀ t,
        (⟨J k t, tangential F k t⟩ : ℂ) =
          (‖(⟨J k t, tangential F k t⟩ : ℂ)‖ : ℂ) * Complex.exp ((θ k t : ℂ) * Complex.I)
    let wind : (κ → ℝ → ℝ) → ℝ := fun θ => ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi)
    let Noncritical : (M → ℝ) → Prop := fun F =>
      ∃ (zF u : V) (U : M → ℝ), Represents zF F ∧ T u = T zF ∧
        (∀ w : V, T w = T zF → bulk u ≤ bulk w) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x ≠ 0) ∧
        Represents u U
    ∃ hCW : FiniteCWType M,
    let χ : ℤ := @eulerChar M _ hCW
    (∀ F, Smooth F → ∃! J, CurrentDensity F J) ∧
    (∃ F J θ, Smooth F ∧ CurrentDensity F J ∧ Defined F J ∧ ArgumentLift F J θ ∧
      wind θ = -χ) ∧
    (∀ F J θ, Smooth F → CurrentDensity F J → Defined F J → ArgumentLift F J θ →
      wind θ ≤ -χ ∧ (wind θ = -χ ↔ Noncritical F)) ∧
    (∀ F J, Smooth F → CurrentDensity F J → Noncritical F → Defined F J) ∧
    ∀ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) → (∀ i, Injective (e i)) →
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) → (⋃ i, range (e i)) = univ →
      -χ = 2 * (surfaceGenus (BoundaryCappedSpace SurfaceExtension.capBoundaryInclusion e) : ℤ) +
        Fintype.card κ - 2 := by
  exact theorem_1_7_of_coOrientedClauses c hc horient hcover root hroot hbd hp hpTop g σ hσ hσpos
    ρ hρ γ hγ hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos
    (Decompose17.coOrientedClauses17_of_premises h2 h3 h4 c hc horient hcover hbd hp hpTop g σ hσ
      hσpos γ hγ hγperiodic hγboundary hγinj hγcover hγpositive dens hdens hdensperiodic hdenspos)

end PLaplaceGenus

#print axioms PLaplaceGenus.Decompose17.injective_mfderiv_of_conformal
#print axioms PLaplaceGenus.Decompose17.coOrientedClauses17_of_positivePresentation
#print axioms PLaplaceGenus.Decompose17.coOrientedClauses17_of_premises
#print axioms PLaplaceGenus.theorem_1_7_of_premises
