import SurfaceCGO
import GaussianFocusAverage

/-!
# CGO pairs on the surface: the solution fields of `SurfaceCGOAt`

From two families of Lemma 6 on `M` (`SurfacePushIn.exists_surfaceCGO`), for `C₁ = s₁² N` with
parameter `k` and for `C₂ = s₂² N` with parameter `-k`, conjugated, we build the real functions
`v₁ w₁ v₂ w₂` of `SurfaceCGOAt` with
`(s₁ v₁ + i s₁ w₁)(s₂ v₂ + i s₂ w₂) = gaussPhase (Φ ∘ ψ) k · (a + r₁) · conj (a + r₂)`.

* `exists_compact_interior_superset_range_toY` : the choice of `X`: a compact neighbourhood of the
  compact set `ψ M` in `Y`; with a finite chart family covering it.
* `surfaceCGO_pair_fields` : the combinator (two families ↦ the solution fields).
* `exists_surfaceCGO_pair` : the same from the data of `exists_surfaceCGO`.
-/

open Set Filter Function Complex Metric Bornology TopologicalSpace Matrix
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

theorem exists_norm_le_of_eventually_cobounded {P : ℂ → Prop}
    (h : ∀ᶠ k in cobounded ℂ, P k) : ∃ R : ℝ, ∀ k, R ≤ ‖k‖ → P k := by
  rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at h
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun k hk => hR ‖k‖ hk k rfl⟩

section Neg

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- Solutions of `div (A ∇ ·) = 0` are stable under negation. -/
theorem chartDivergence_neg_eq_zero (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (A : ChartPlane → Mat₂) {g : M → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) {i : ι}
    {q : ChartPlane} (hq : q ∈ (c i).domain)
    (h : chartDivergence (fun x => A x *ᵥ surfaceChartCovector g (c i) x) q = 0) :
    chartDivergence (fun x => A x *ᵥ surfaceChartCovector (fun y => -g y) (c i) x) q = 0 := by
  have hng : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => -g y) := hg.neg
  have e : (fun x => A x *ᵥ surfaceChartCovector (fun y => -g y) (c i) x) =ᶠ[𝓝 q]
      fun x => -(A x *ᵥ surfaceChartCovector g (c i) x) := by
    filter_upwards [(c i).domain.isOpen.mem_nhds hq] with y hy
    rw [surfaceChartCovector_eq_chartGrad hc hng hy, surfaceChartCovector_eq_chartGrad hc hg hy,
      ← Matrix.mulVec_neg]
    congr 1
    funext l
    have : ((fun y => -g y) ∘ (c i).coordinates.symm) = -(g ∘ (c i).coordinates.symm) := rfl
    simp only [chartGrad, this, fderiv_neg, Pi.neg_apply, neg_apply]
  rw [chartDivergence_congr e]
  have hneg : ∀ Ψ : ChartPlane → Covector, chartDivergence (fun x => -Ψ x) q =
      -chartDivergence Ψ q := by
    intro Ψ
    unfold chartDivergence
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : (fun x => (-Ψ x) l) = -(fun x => Ψ x l) := rfl
    rw [this, fderiv_neg, neg_apply]
  rw [hneg, h, neg_zero]

/-- **The solution fields of `SurfaceCGOAt` from two CGO families.** Family `1` (for `C₁ = s₁² N`)
is used at `k`, family `2` (for `C₂ = s₂² N`) at `-k` and conjugated. -/
theorem surfaceCGO_pair_fields (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {C₁ C₂ : SurfaceConductivityDensity c} {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x) (F₀ a : M → ℂ)
    {u₁ ρ₁ u₂ ρ₂ : ℂ → M → ℂ}
    (hu₁ : ∀ k x, u₁ k x = cexp (k * F₀ x) * (a x + ρ₁ k x))
    (hu₂ : ∀ k x, u₂ k x = cexp (k * F₀ x) * (a x + ρ₂ k x))
    (hsm₁ : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u₁ k))
    (hsm₂ : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u₂ k))
    (hdiv₁ : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₁.coeff i x *ᵥ
        surfaceChartCovector (fun y => (u₁ k y).re / s₁ y) (c i) x) q = 0 ∧
      chartDivergence (fun x => C₁.coeff i x *ᵥ
        surfaceChartCovector (fun y => (u₁ k y).im / s₁ y) (c i) x) q = 0)
    (hdiv₂ : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₂.coeff i x *ᵥ
        surfaceChartCovector (fun y => (u₂ k y).re / s₂ y) (c i) x) q = 0 ∧
      chartDivergence (fun x => C₂.coeff i x *ᵥ
        surfaceChartCovector (fun y => (u₂ k y).im / s₂ y) (c i) x) q = 0) :
    ∃ (R : ℝ) (v₁ w₁ v₂ w₂ : ℂ → M → ℝ) (r₁ r₂ : ℂ → M → ℂ),
      (∀ k x, r₁ k x = ρ₁ k x) ∧ (∀ k x, r₂ k x = ρ₂ (-k) x) ∧
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₁ k)) ∧
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ k)) ∧
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₂ k)) ∧
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ k)) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (v₁ k) (c i) x) q = 0) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (w₁ k) (c i) x) q = 0) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (v₂ k) (c i) x) q = 0) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (w₂ k) (c i) x) q = 0) ∧
      (∀ k z,
        (((s₁ z * v₁ k z : ℝ) : ℂ) + Complex.I * ((s₁ z * w₁ k z : ℝ) : ℂ)) *
          (((s₂ z * v₂ k z : ℝ) : ℂ) + Complex.I * ((s₂ z * w₂ k z : ℝ) : ℂ)) =
          gaussPhase F₀ k z * ((a z + r₁ k z) * (starRingEnd ℂ) (a z + r₂ k z))) := by
  have hsm₂' := tendsto_neg_cobounded.eventually hsm₂
  have hdiv₂' := tendsto_neg_cobounded.eventually hdiv₂
  obtain ⟨R, hR⟩ := exists_norm_le_of_eventually_cobounded
    (((hsm₁.and hdiv₁).and hsm₂').and hdiv₂')
  refine ⟨R, fun k y => (u₁ k y).re / s₁ y, fun k y => (u₁ k y).im / s₁ y,
    fun k y => (u₂ (-k) y).re / s₂ y, fun k y => -(u₂ (-k) y).im / s₂ y, ρ₁,
    fun k => ρ₂ (-k), fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact (Complex.reCLM.contDiff.comp_contMDiff (hR k hk).1.1.1).div₀ hs₁
      fun x => (hs₁pos x).ne'
  · intro k hk
    exact (Complex.imCLM.contDiff.comp_contMDiff (hR k hk).1.1.1).div₀ hs₁
      fun x => (hs₁pos x).ne'
  · intro k hk
    exact (Complex.reCLM.contDiff.comp_contMDiff (hR k hk).1.2).div₀ hs₂
      fun x => (hs₂pos x).ne'
  · intro k hk
    exact (Complex.imCLM.contDiff.comp_contMDiff (hR k hk).1.2).neg.div₀ hs₂
      fun x => (hs₂pos x).ne'
  · intro k hk i q hq
    exact ((hR k hk).1.1.2 i q hq).1
  · intro k hk i q hq
    exact ((hR k hk).1.1.2 i q hq).2
  · intro k hk i q hq
    exact ((hR k hk).2 i q hq).1
  · intro k hk i q hq
    have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => (u₂ (-k) y).im / s₂ y) :=
      (Complex.imCLM.contDiff.comp_contMDiff (hR k hk).1.2).div₀ hs₂ fun x => (hs₂pos x).ne'
    have h := chartDivergence_neg_eq_zero hc (C₂.coeff i) hg hq ((hR k hk).2 i q hq).2
    have e : (fun y => -((u₂ (-k) y).im / s₂ y)) = fun y => -(u₂ (-k) y).im / s₂ y :=
      funext fun y => (neg_div _ _).symm
    rw [e] at h
    exact h
  · intro k z
    have h1 : (((s₁ z * ((u₁ k z).re / s₁ z) : ℝ) : ℂ) +
        Complex.I * ((s₁ z * ((u₁ k z).im / s₁ z) : ℝ) : ℂ)) = u₁ k z := by
      rw [mul_div_cancel₀ _ (hs₁pos z).ne', mul_div_cancel₀ _ (hs₁pos z).ne', mul_comm]
      exact Complex.re_add_im _
    have h2 : (((s₂ z * ((u₂ (-k) z).re / s₂ z) : ℝ) : ℂ) +
        Complex.I * ((s₂ z * (-(u₂ (-k) z).im / s₂ z) : ℝ) : ℂ)) =
        (starRingEnd ℂ) (u₂ (-k) z) := by
      rw [mul_div_cancel₀ _ (hs₂pos z).ne', mul_div_cancel₀ _ (hs₂pos z).ne']
      apply Complex.ext <;> simp
    simp only
    rw [h1, h2, hu₁, hu₂, gaussPhase_eq, map_mul, ← Complex.exp_conj]
    have : cexp (k * F₀ z - (starRingEnd ℂ) (k * F₀ z)) =
        cexp (k * F₀ z) * cexp ((starRingEnd ℂ) (-k * F₀ z)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [neg_mul, map_neg]
      ring
    rw [this]
    ring

/-- **The common factor as an interior conformal density.** For the determinant-one smooth
factor `Ns` (as produced by `exists_fixedFactorData`), `N = Ns.toInteriorConformalDensity …`
agrees with `Ns` on the open half balls (hypothesis `hNN` of `exists_surfaceCGO`). -/
theorem toInteriorConformalDensity_coeff_eq_of_det_one
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {Ns : SurfaceConductivityDensity c} (hNs : Ns.IsSmooth c)
    (hdet : ∀ k, ∀ q ∈ (c k).coordinateClosure, (Ns.coeff k q).det = 1) :
    ∀ k, ∀ q ∈ (c k).domain,
      (Ns.toInteriorConformalDensity hNs hc horient).coeff k q = Ns.coeff k q := by
  intro k q hq
  rw [SurfaceConductivityDensity.toInteriorConformalDensity_coeff, normalizedDensity,
    hdet k q ((c k).domain_subset_coordinateClosure (hc k) hq)]
  simp

end Neg

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

include hψ in
/-- **The choice of `X`.** For compact `M`, the compact set `ψ M` of the open Riemann surface `Y`
has a compact neighbourhood `X`, `ψ M ⊆ interior X`, and a finite holomorphic chart family covers
`X`. (Interior-of-`X` regularity in Lemma 6 then covers `ψ M`, i.e. `M` up to the boundary.) -/
theorem exists_compact_nhds_range_toY [CompactSpace M] :
    ∃ X : Set (ConformalOpen hA Q), IsCompact X ∧ (∀ x, toY hA hU x ∈ interior X) ∧
      ∃ (s : Finset (ConformalOpen hA Q)) (F : HolChartFamily (ConformalOpen hA Q) s),
        F.covers X := by
  have : LocallyCompactSpace (ConformalOpen hA Q) :=
    ChartedSpace.locallyCompactSpace ℂ (ConformalOpen hA Q)
  obtain ⟨X, hX, hsub⟩ := exists_compact_superset (isCompact_range (continuous_toY hA hψ hU (Q := Q)))
  obtain ⟨s, F, hF⟩ := HolChartFamily.exists_covers hX
  exact ⟨X, hX, fun x => hsub ⟨x, rfl⟩, s, F, hF⟩

variable {ι' : Type*} [Fintype ι'] {F : HolChartFamily (ConformalOpen hA Q) ι'}
  {X : Set (ConformalOpen hA Q)}

/-- **CGO pairs on `M`: the solution fields of `SurfaceCGOAt`.** Two conductivities
`C₁ = s₁² Ns`, `C₂ = s₂² Ns` with the common conformal factor `Ns` (`= N` on the open half balls),
realized in the same `Y` with the same phase `Φ` and amplitude `aY`; `Sⱼ` smooth positive on `Y`
with `Sⱼ ∘ ψ = sⱼ`. Then for `|k| ≥ R` the real functions `v₁ w₁ v₂ w₂` are smooth on `M`, solve
`div (Cⱼ ∇ ·) = 0` in every surface chart, and satisfy the product formula of `SurfaceCGOAt` with
`F = Φ ∘ ψ`, `a = aY ∘ ψ`, and remainders `r₁ k → 0`, `r₂ k → 0` uniformly on `M`. -/
theorem exists_surfaceCGO_pair
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (hX : IsCompact X) (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X)
    {D D' : F.ParametrixData X} (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    {aY : ConformalOpen hA Q → ℂ} (ha : ∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target)
    {Ns : SurfaceConductivityDensity c} (hNs : Ns.IsSmooth c)
    (hNN : ∀ k, ∀ q ∈ (c k).domain, N.coeff k q = Ns.coeff k q)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple Ns s₁)
    (hC₂ : C₂.IsScalarMultiple Ns s₂)
    {S₁ S₂ : ConformalOpen hA Q → ℝ}
    (hS₁ : ∀ j, ContDiffOn ℝ ∞ (fun w => S₁ ((F.chart j).symm w)) (F.chart j).target)
    (hS₂ : ∀ j, ContDiffOn ℝ ∞ (fun w => S₂ ((F.chart j).symm w)) (F.chart j).target)
    (hS₁pos : ∀ y, 0 < S₁ y) (hS₂pos : ∀ y, 0 < S₂ y)
    (hS₁s : ∀ x, S₁ (toY hA hU x) = s₁ x) (hS₂s : ∀ x, S₂ (toY hA hU x) = s₂ x) :
    ∃ (R : ℝ) (v₁ w₁ v₂ w₂ : ℂ → M → ℝ) (r₁ r₂ : ℂ → M → ℂ),
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₁ k)) ∧
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ k)) ∧
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₂ k)) ∧
      (∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ k)) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (v₁ k) (c i) x) q = 0) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (w₁ k) (c i) x) q = 0) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (v₂ k) (c i) x) q = 0) ∧
      (∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (w₂ k) (c i) x) q = 0) ∧
      (∀ k z,
        (((s₁ z * v₁ k z : ℝ) : ℂ) + Complex.I * ((s₁ z * w₁ k z : ℝ) : ℂ)) *
          (((s₂ z * v₂ k z : ℝ) : ℂ) + Complex.I * ((s₂ z * w₂ k z : ℝ) : ℂ)) =
          gaussPhase (fun x => Φ (toY hA hU x)) k z *
            ((aY (toY hA hU z) + r₁ k z) * (starRingEnd ℂ) (aY (toY hA hU z) + r₂ k z))) ∧
      (∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₁ k) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₂ k)) ∧
      (∀ ε > 0, ∀ᶠ k in cobounded ℂ, ∀ z, ‖r₁ k z‖ ≤ ε ∧ ‖r₂ k z‖ ≤ ε) := by
  obtain ⟨u₁, ρ₁, -, hu₁, -, hsm₁, hρsm₁, hdiv₁, hsup₁, -⟩ :=
    exists_surfaceCGO hA hψ hinj hint hbij hor N hU hQ hX hF hψX RS RT hΦ ha hNs hNN hs₁ hs₁pos
      hC₁ hS₁ hS₁pos hS₁s
  obtain ⟨u₂, ρ₂, -, hu₂, -, hsm₂, hρsm₂, hdiv₂, hsup₂, -⟩ :=
    exists_surfaceCGO hA hψ hinj hint hbij hor N hU hQ hX hF hψX RS RT hΦ ha hNs hNN hs₂ hs₂pos
      hC₂ hS₂ hS₂pos hS₂s
  obtain ⟨R, v₁, w₁, v₂, w₂, r₁, r₂, hr₁, hr₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    surfaceCGO_pair_fields hA.mem_atlas hs₁ hs₂ hs₁pos hs₂pos (fun x => Φ (toY hA hU x))
      (fun x => aY (toY hA hU x)) hu₁ hu₂ hsm₁ hsm₂ hdiv₁ hdiv₂
  refine ⟨R, v₁, w₁, v₂, w₂, r₁, r₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_⟩
  · filter_upwards [hρsm₁, tendsto_neg_cobounded.eventually hρsm₂] with k hk1 hk2
    have e1 : r₁ k = ρ₁ k := funext (hr₁ k)
    have e2 : r₂ k = ρ₂ (-k) := funext (hr₂ k)
    rw [e1, e2]
    exact ⟨hk1, hk2⟩
  · intro ε hε
    filter_upwards [hsup₁ ε hε, tendsto_neg_cobounded.eventually (hsup₂ ε hε)] with k hk1 hk2 z
    rw [hr₁, hr₂]
    exact ⟨hk1 z, hk2 z⟩

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.chartDivergence_neg_eq_zero
#print axioms PLaplaceGenus.surfaceCGO_pair_fields
#print axioms PLaplaceGenus.toInteriorConformalDensity_coeff_eq_of_det_one
#print axioms PLaplaceGenus.SurfacePushIn.exists_compact_nhds_range_toY
#print axioms PLaplaceGenus.SurfacePushIn.exists_surfaceCGO_pair
