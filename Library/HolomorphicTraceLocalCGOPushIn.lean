import HolomorphicTraceLocalCGOChart
import HolomorphicTraceLocalCGOSup

/-!
# Lemma 9, surface 1: the chart form of the local CGO family from Lemma 6 on the push-in surface

`SurfacePushIn.firstSurfaceChartCGO_of_pushIn` : in the setting of Lemma 6 on `M`
(`exists_surfaceCGO`: push-in `ψ`, `Y = ConformalOpen hA Q`, chart family `F` covering the compact
`X ⊇ ψ M`, corrections `RS`, `RT`, oscillating phase `Φ`, `C₁ = s² Ns`, conformal factor
`S ∘ ψ = s`) and amplitude `1`, the data `FirstSurfaceChartCGO k C₁ f g x₀` exist as soon as

* `toY` of the face point `x₀` lies in the core set of a chart `j` of `F`;
* a globally `C¹` reading `Φ₁` of `chart j ∘ toY ∘ coordinates⁻¹` along the face parameters `O`
  is nondegenerate, conformal for `normalizedDensity C₁` and injective there;
* the phase has the boundary values `Φ (toY b) = g b + i f b` at the face points of `O`;
* `s = (det C₁)^{1/4}` at the face points of `O`.

`Ω` is a small disc around the chart image of the face point, inside the chart core and the slice
of `interior X`; the remainders are bounded there by `exists_surfaceCGO_interiorSlice`; `Φ` is
nonconstant on `Ω` because its critical set in the core slice is null.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Matrix Complex Bornology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

namespace SurfacePushIn

local notation "E" => ChartPlane

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

variable {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'} {X : Set (ConformalOpen hA Q)}
  [Fintype ι']

open HolChartFamily HolChartFamily.ParametrixData in
/-- **`FirstSurfaceChartCGO` from Lemma 6 on the push-in surface**, a chart reading of the push-in
along the face and a phase with boundary values `g + i f`. -/
theorem firstSurfaceChartCGO_of_pushIn [Fintype ι]
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (hX : IsCompact X) (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X)
    {D D' : F.ParametrixData X} (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    {Ns : SurfaceConductivityDensity c} (hNs : Ns.IsSmooth c)
    (hNN : ∀ k, ∀ q ∈ (c k).domain, N.coeff k q = Ns.coeff k q)
    {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x)
    {C₁ : SurfaceConductivityDensity c} (hC : C₁.IsScalarMultiple Ns s)
    {S : ConformalOpen hA Q → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target)
    (hSpos : ∀ y, 0 < S y) (hSs : ∀ x, S (toY hA hU x) = s x)
    {k : ι} {f g : M → ℝ} {x₀ : ℝ} (j : ι')
    (hj : toY hA hU ((c k).coordinates.symm (stripToFace (x₀, 0))) ∈ F.coreSet j)
    {O : Set ℝ} (hO : IsOpen O) (hx₀ : x₀ ∈ O) (hOw : O ⊆ stripWindow (c k))
    {Φ₁ : E → ℂ} (hΦ₁ : ContDiff ℝ 1 Φ₁)
    (hdet₁ : ∀ x ∈ O, (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det ≠ 0)
    (hP₁ : ∀ x ∈ O, chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))) *
        normalizedDensity (C₁.coeff k (stripToFace (x, 0))) *
        (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))))ᵀ =
      (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det • (1 : Mat₂))
    (hinj₁ : InjOn (fun x => Φ₁ (stripToFace (x, 0))) O)
    (hread : ∀ x ∈ O, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
      toY hA hU ((c k).coordinates.symm y) ∈ (F.chart j).source ∧
        Φ₁ y = F.chart j (toY hA hU ((c k).coordinates.symm y)))
    (hΦb : ∀ x ∈ O, Φ (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) =
      (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
        I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ))
    (hsγ : ∀ x ∈ O, s ((c k).coordinates.symm (stripToFace (x, 0))) =
      Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)) :
    Nonempty (FirstSurfaceChartCGO k C₁ f g x₀) := by
  classical
  -- Lemma 6 with amplitude `1`
  obtain ⟨u, ρ, ρY, hu, hρ, hus, -, heq, -, hgrad, hsup, hsm⟩ :=
    exists_surfaceCGO_interiorSlice hA hψ hinj hint hbij hor N hU hQ hX hF hψX RS RT hΦ
      (aY := fun _ => (1 : ℂ)) (fun j => by
        show DifferentiableOn ℂ (fun _ => (1 : ℂ)) _
        exact differentiableOn_const _)
      hNs hNN hs hspos hC hS hSpos hSs
  -- the base point in the chart
  set b₀ := (c k).coordinates.symm (stripToFace (x₀, 0))
  set z₀ := F.chart j (toY hA hU b₀)
  have hsrc : toY hA hU b₀ ∈ (F.chart j).source := F.coreSet_subset_source j hj
  have hz₀core : z₀ ∈ interior (F.core j) := by
    obtain ⟨w, hw, hwy⟩ := hj
    have hwt : w ∈ (F.chart j).target := F.core_subset_target j (interior_subset hw)
    show F.chart j (toY hA hU b₀) ∈ _
    rw [← hwy, (F.chart j).right_inv hwt]
    exact hw
  have hz₀sl : z₀ ∈ F.interiorSlice X j := by
    refine ⟨(F.chart j).map_source hsrc, ?_⟩
    rw [mem_preimage, (F.chart j).left_inv hsrc]
    exact hψX b₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter (F.isOpen_interiorSlice X j))
    z₀ ⟨hz₀core, hz₀sl⟩
  set Ω := ball z₀ r
  have hΩsl : Ω ⊆ F.interiorSlice X j := fun z hz => (hball hz).2
  have hΩt : Ω ⊆ (F.chart j).target := fun z hz => (hΩsl hz).1
  -- the face reading at the face points
  have hface : ∀ x ∈ O, Φ₁ (stripToFace (x, 0)) =
      F.chart j (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) :=
    fun x hx => ((hread x hx).self_of_nhdsWithin (face_mem_coordinateClosure k (hOw hx))).2
  -- the parameters
  set O' := O ∩ (fun x => Φ₁ (stripToFace (x, 0))) ⁻¹' Ω
  have hO' : IsOpen O' :=
    hO.inter (isOpen_ball.preimage (hΦ₁.continuous.comp contDiff_stripToFace_face.continuous))
  have hx₀' : x₀ ∈ O' := ⟨hx₀, by
    show Φ₁ (stripToFace (x₀, 0)) ∈ Ω
    rw [hface x₀ hx₀]
    exact mem_ball_self hr⟩
  have hO'O : O' ⊆ O := inter_subset_left
  -- the remainders, trivial for the parameters without smoothness
  let good : ℂ → Prop := fun κ => ∀ j,
    ContDiffOn ℝ ∞ (fun w => ρY κ ((F.chart j).symm w)) (F.interiorSlice X j)
  let ρY' : ℂ → ConformalOpen hA Q → ℂ := fun κ => if good κ then ρY κ else fun _ => 0
  let u' : ℂ → M → ℂ := fun κ p => cexp (κ * Φ (toY hA hU p)) * (1 + ρY' κ (toY hA hU p))
  have hgood : ∀ κ, good κ → ρY' κ = ρY κ := fun κ hκ => by simp only [ρY', hκ, ↓reduceIte]
  have hu' : ∀ κ, good κ → u' κ = u κ := fun κ hκ => funext fun p => by
    simp only [u', hgood κ hκ, hu, hρ]
  refine ⟨{
    O := O'
    hO := hO'
    hx₀ := hx₀'
    hOw := hO'O.trans hOw
    Φ₁ := Φ₁
    hΦ₁ := hΦ₁
    hdet₁ := fun x hx => hdet₁ x (hO'O hx)
    hP₁ := fun x hx => hP₁ x (hO'O hx)
    hinj := hinj₁.mono hO'O
    Y := ConformalOpen hA Q
    ζ := toY hA hU
    e := F.chart j
    Ω := Ω
    hΩ := isOpen_ball
    hΩc := (convex_ball z₀ r).isPreconnected
    hΩe := hΩt
    hOΩ := fun x hx => hx.2
    hread := fun x hx => hread x (hO'O hx)
    Φ := Φ
    hΦ := (hΦ.holo j).mono hΩt
    hnc := ?_
    hΦb := fun x hx => hΦb x (hO'O hx)
    S := S
    hS := ((hS j).of_le (by simp)).mono hΩt
    hSpos := fun z _ => hSpos _
    s := s
    hs := hs
    hspos := hspos
    hSs := hSs
    hsγ := fun x hx => hsγ x (hO'O hx)
    ρY := ρY'
    hρd := ?_
    hρ0 := ?_
    hρ1 := ?_
    u := u'
    hu := fun _ _ => rfl
    hus := ?_
    heq := ?_ }⟩
  · -- the phase is not constant on `Ω`: its critical set in the core slice is null
    by_contra hcon
    push Not at hcon
    have hsub : Ω ⊆ {z ∈ F.coreSlice X j | deriv (F.phaseChart Φ j) z = 0} := by
      intro z hz
      refine ⟨⟨interior_subset (hball hz).1, (interior_subset (hΩsl hz).2 : _)⟩, ?_⟩
      exact hcon z hz
    have h0 := measure_mono_null hsub (hΦ.crit j)
    exact (measure_ball_pos volume z₀ hr).ne' h0
  · intro κ z hz
    by_cases hκ : good κ
    · rw [hgood κ hκ]
      exact ((hκ j).contDiffAt ((F.isOpen_interiorSlice X j).mem_nhds (hΩsl hz))).differentiableAt
        (by simp)
    · have : ρY' κ = fun _ => 0 := by simp only [ρY', hκ, ↓reduceIte]
      rw [this]
      exact differentiableAt_const _
  · intro K hK _ δ hδ
    filter_upwards [hsup δ hδ, hsm] with κ hκ hκg z hz
    rw [hgood κ hκg]
    exact hκ j z (hΩsl (hK hz))
  · intro K hK hKc δ hδ
    filter_upwards [hgrad j K hKc (hK.trans hΩsl) δ hδ, hsm] with κ hκ hκg z hz
    rw [hgood κ hκg]
    exact hκ z hz
  · filter_upwards [hus, hsm] with κ hκ hκg
    rw [hu' κ hκg]
    exact hκ
  · filter_upwards [heq, hsm] with κ hκ hκg
    rw [hu' κ hκg]
    exact hκ

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfacePushIn.firstSurfaceChartCGO_of_pushIn
