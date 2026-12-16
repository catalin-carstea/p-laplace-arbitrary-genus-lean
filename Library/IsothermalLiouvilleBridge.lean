import IsothermalSmoothUpgrade
import PlanarLiouvilleTransform
import SurfaceDensitySplitting
import SurfaceBoundaryIsothermalChart

open Matrix Set Filter InnerProductSpace Laplacian
open scoped Matrix Topology ContDiff Manifold

/-!
# Isothermal charts and the Liouville transform

Connects the complex isothermal coordinates of the project
(`exists_smooth_normalizedConductivityChart`,
`RelativelyCompactSurfaceChart.exists_smooth_isothermalChart_at_innerBoundary`) to the
real-variable Liouville transform of `PlanarLiouvilleTransform`. For a complex coordinate
`e : ℂ ≃ₜ ℂ`, the real chart is `φ = chartComplexIso⁻¹ ∘ e ∘ chartComplexIso`, whose
Euclidean Jacobian is the real Jacobian of `e` (`euclideanJacobian_conj_chart`). If `e`
normalizes `normalizedDensity A`, then `φ` pushes `A = √det A • normalizedDensity A` to the
scalar field `σ' • 1` with `σ' = √det A ∘ φ⁻¹`, and the conductivity equation
`div (A ∇u) = 0` becomes `Δ w = q w` with `w = √σ' (u ∘ φ⁻¹)`, `q = liouvillePotential σ'`.
The inverse `φ⁻¹` is smooth by the inverse function theorem.
-/

noncomputable section

namespace PLaplaceGenus

theorem hasFDerivAt_conj_chart {e : ℂ → ℂ} {y : ChartPlane}
    (he : DifferentiableAt ℝ e (chartComplexIso y)) :
    HasFDerivAt (fun y => chartComplexIso.symm (e (chartComplexIso y)))
      ((chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).comp
        ((fderiv ℝ e (chartComplexIso y)).comp
          (chartComplexIso.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ))) y :=
  chartComplexIso.symm.toContinuousLinearEquiv.hasFDerivAt.comp y
    (he.hasFDerivAt.comp y chartComplexIso.toContinuousLinearEquiv.hasFDerivAt)

theorem euclideanJacobian_conj_chart {e : ℂ → ℂ} {y : ChartPlane}
    (he : DifferentiableAt ℝ e (chartComplexIso y)) :
    euclideanJacobian (fderiv ℝ (fun y => chartComplexIso.symm (e (chartComplexIso y))) y) =
      complexRealJacobian (fderiv ℝ e (chartComplexIso y)) := by
  rw [(hasFDerivAt_conj_chart he).fderiv, ← complexRealJacobian_chartComplexIso_conj]
  congr 1
  ext z; simp

/-- The conjugated chart as a homeomorphism of the chart plane. -/
def conjChartHomeomorph (e : ℂ ≃ₜ ℂ) : ChartPlane ≃ₜ ChartPlane :=
  (chartComplexIso.toHomeomorph.trans e).trans chartComplexIso.symm.toHomeomorph

theorem conjChartHomeomorph_apply (e : ℂ ≃ₜ ℂ) (y : ChartPlane) :
    conjChartHomeomorph e y = chartComplexIso.symm (e (chartComplexIso y)) := rfl

theorem conjChartHomeomorph_symm_apply (e : ℂ ≃ₜ ℂ) (z : ChartPlane) :
    (conjChartHomeomorph e).symm z = chartComplexIso.symm (e.symm (chartComplexIso z)) := rfl

/-- **Inverse function theorem for a conjugated isothermal chart.** -/
theorem contDiffAt_conj_chart_symm {e : ℂ ≃ₜ ℂ} {x : ChartPlane} {n : WithTop ℕ∞}
    (he : DifferentiableAt ℝ e (chartComplexIso x))
    (hdet : (complexRealJacobian (fderiv ℝ e (chartComplexIso x))).det ≠ 0)
    (hφ : ContDiffAt ℝ n (fun y => chartComplexIso.symm (e (chartComplexIso y))) x) :
    ContDiffAt ℝ n (fun z => chartComplexIso.symm (e.symm (chartComplexIso z)))
      (chartComplexIso.symm (e (chartComplexIso x))) := by
  let g := conjChartHomeomorph e
  have hD : LinearMap.det ((fderiv ℝ (fun y => chartComplexIso.symm (e (chartComplexIso y))) x :
      ChartPlane →L[ℝ] ChartPlane) : ChartPlane →ₗ[ℝ] ChartPlane) ≠ 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    have := euclideanJacobian_conj_chart he
    simp only [euclideanJacobian] at this
    rw [this]
    exact hdet
  let L : ChartPlane ≃L[ℝ] ChartPlane :=
    (LinearMap.equivOfDetNeZero _ hD).toContinuousLinearEquiv
  have hL : (L : ChartPlane →L[ℝ] ChartPlane) =
      fderiv ℝ (fun y => chartComplexIso.symm (e (chartComplexIso y))) x := rfl
  have hgd : HasFDerivAt (g.toOpenPartialHomeomorph : ChartPlane → ChartPlane)
      (L : ChartPlane →L[ℝ] ChartPlane) (g.toOpenPartialHomeomorph.symm (g x)) := by
    have e1 : g.toOpenPartialHomeomorph.symm (g x) = x := g.symm_apply_apply x
    rw [e1, hL]
    exact (hasFDerivAt_conj_chart he).differentiableAt.hasFDerivAt
  have e1 : g.toOpenPartialHomeomorph.symm (g x) = x := g.symm_apply_apply x
  have hφ' : ContDiffAt ℝ n (g.toOpenPartialHomeomorph : ChartPlane → ChartPlane)
      (g.toOpenPartialHomeomorph.symm (g x)) := by
    rw [e1]; exact hφ
  exact g.toOpenPartialHomeomorph.contDiffAt_symm (n := n) (mem_univ _) hgd hφ'

/-- `√det A` is `C²` on an open set where `A` is `C²` and positive definite. -/
theorem sqrtDet_contDiffOn {U : Set ChartPlane} {A : ChartPlane → Mat₂} {n : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffOn ℝ n (fun y => A y i j) U) (hApos : ∀ y ∈ U, (A y).PosDef) :
    ContDiffOn ℝ n (fun y => √(A y).det) U := by
  have hdet : ContDiffOn ℝ n (fun y => (A y).det) U := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  exact hdet.sqrt fun y hy => (hApos y hy).det_pos.ne'

/-- Smoothness of the transported data: for a `C²` isothermal coordinate `e` on an open
set `U` with invertible Jacobian, a function `f` that is `C²` on `U` is `C²` after
transport by the real chart, at the image of each point of `U`. -/
theorem contDiffAt_comp_conj_chart_symm {U : Set ChartPlane} (hU : IsOpen U) {e : ℂ ≃ₜ ℂ}
    {n : WithTop ℕ∞} (he : Differentiable ℝ e)
    (heU : ContDiffOn ℝ n (fun y => e (chartComplexIso y)) U)
    (hdet : ∀ y ∈ U, (complexRealJacobian (fderiv ℝ e (chartComplexIso y))).det ≠ 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPlane → F}
    (hf : ContDiffOn ℝ n f U) {x : ChartPlane} (hx : x ∈ U) :
    ContDiffAt ℝ n (fun z => f (chartComplexIso.symm (e.symm (chartComplexIso z))))
      (chartComplexIso.symm (e (chartComplexIso x))) := by
  have hφ : ContDiffAt ℝ n (fun y => chartComplexIso.symm (e (chartComplexIso y))) x :=
    chartComplexIso.symm.contDiff.contDiffAt.comp x (heU.contDiffAt (hU.mem_nhds hx))
  have hψ := contDiffAt_conj_chart_symm (he _) (hdet x hx) hφ
  have hfx : ContDiffAt ℝ n f
      (chartComplexIso.symm (e.symm (chartComplexIso
        (chartComplexIso.symm (e (chartComplexIso x)))))) := by
    simpa using hf.contDiffAt (hU.mem_nhds hx)
  exact ContDiffAt.comp (g := f)
    (f := fun z => chartComplexIso.symm (e.symm (chartComplexIso z))) _ hfx hψ

/-- **Liouville transform in an actual isothermal chart.** Let `A` be a `C²` positive
definite coefficient field on an open set `U` of the chart plane and `e` a complex
coordinate normalizing `normalizedDensity A` on `U`. Write `φ` for the real chart
`chartComplexIso⁻¹ ∘ e ∘ chartComplexIso`, `ψ` for its inverse, `σ' = √det A ∘ ψ` and
`u' = u ∘ ψ`. Then at each `x ∈ U`,
`div (A ∇u) (x) = det P(x) · √σ' (Δ w - q w)(φ x)` with `w = √σ' u'`, `q = Δ√σ' / √σ'`,
where `P` is the real Jacobian of `e`. -/
theorem coordinateDivergence_conjChart_eq_liouville {U : Set ChartPlane} (hU : IsOpen U)
    {A : ChartPlane → Mat₂} (hA : ∀ i j, ContDiffOn ℝ 2 (fun y => A y i j) U)
    (hApos : ∀ y ∈ U, (A y).PosDef)
    {e : ℂ ≃ₜ ℂ} (he : Differentiable ℝ e)
    (heU : ContDiffOn ℝ 2 (fun y => e (chartComplexIso y)) U)
    (hN : ∀ y ∈ U, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (A y) * Pᵀ) = 1)
    {u : ChartPlane → ℝ} (hu : ContDiffOn ℝ 2 u U) {x : ChartPlane} (hx : x ∈ U) :
    let φ : ChartPlane → ChartPlane := fun y => chartComplexIso.symm (e (chartComplexIso y))
    let ψ : ChartPlane → ChartPlane := fun z => chartComplexIso.symm (e.symm (chartComplexIso z))
    let σ' : ChartPlane → ℝ := fun z => √(A (ψ z)).det
    let u' : ChartPlane → ℝ := fun z => u (ψ z)
    coordinateDivergence (fun y => WithLp.toLp 2
        (A y *ᵥ fun j => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ j))) x =
      (complexRealJacobian (fderiv ℝ e (chartComplexIso x))).det * (√(σ' (φ x)) *
        (Δ (fun z => √(σ' z) * u' z) (φ x) -
          liouvillePotential σ' (φ x) * (√(σ' (φ x)) * u' (φ x)))) := by
  intro φ ψ σ' u'
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by simp [φ, ψ]
  have hφ : ContDiffAt ℝ 2 φ x :=
    chartComplexIso.symm.contDiff.contDiffAt.comp x (heU.contDiffAt (hU.mem_nhds hx))
  have hJ : ∀ y, euclideanJacobian (fderiv ℝ φ y) =
      complexRealJacobian (fderiv ℝ e (chartComplexIso y)) := fun y =>
    euclideanJacobian_conj_chart (he _)
  have hdet : ∀ y ∈ U, (complexRealJacobian (fderiv ℝ e (chartComplexIso y))).det ≠ 0 :=
    fun y hy => (hN y hy).1.ne'
  have hs := sqrtDet_contDiffOn hA hApos
  have hσ : ContDiffAt ℝ 2 σ' (φ x) :=
    contDiffAt_comp_conj_chart_symm hU he heU hdet hs hx
  have hu' : ContDiffAt ℝ 2 u' (φ x) :=
    contDiffAt_comp_conj_chart_symm hU he heU hdet hu hx
  have hpos : 0 < σ' (φ x) := by
    simp only [σ', hψφ]
    exact Real.sqrt_pos.2 (hApos x hx).det_pos
  have hpush : ∀ᶠ y in 𝓝 x, (euclideanJacobian (fderiv ℝ φ y)).det⁻¹ •
      (euclideanJacobian (fderiv ℝ φ y) * A y * (euclideanJacobian (fderiv ℝ φ y))ᵀ) =
        σ' (φ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hsplit : A y = √(A y).det • normalizedDensity (A y) := by
      rw [normalizedDensity, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 (hApos y hy).det_pos).ne', one_smul]
    simp only [σ', hψφ, hJ]
    have h := isothermal_push_smul (√(A y).det) (hN y hy).2
    rw [← hsplit] at h
    exact h
  have hueq : u =ᶠ[𝓝 x] u' ∘ φ :=
    Eventually.of_forall fun y => by simp only [Function.comp_apply, u', hψφ]
  rw [coordinateDivergence_isothermalChart_eq_liouville hφ (by rw [hJ]; exact (hN x hx).1)
    hpush hσ hpos hu' hueq, hJ]

/-- **The A.1 conductivity equation as a Schrödinger equation in an isothermal chart.**
With the notation of `coordinateDivergence_conjChart_eq_liouville`,
`div (A ∇u) = 0` at `x ∈ U` iff `w = √σ' (u ∘ ψ)` solves `Δ w = q w` at `φ x`. -/
theorem conductivity_eq_zero_iff_schrodinger_conjChart {U : Set ChartPlane} (hU : IsOpen U)
    {A : ChartPlane → Mat₂} (hA : ∀ i j, ContDiffOn ℝ 2 (fun y => A y i j) U)
    (hApos : ∀ y ∈ U, (A y).PosDef)
    {e : ℂ ≃ₜ ℂ} (he : Differentiable ℝ e)
    (heU : ContDiffOn ℝ 2 (fun y => e (chartComplexIso y)) U)
    (hN : ∀ y ∈ U, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (A y) * Pᵀ) = 1)
    {u : ChartPlane → ℝ} (hu : ContDiffOn ℝ 2 u U) {x : ChartPlane} (hx : x ∈ U) :
    let φ : ChartPlane → ChartPlane := fun y => chartComplexIso.symm (e (chartComplexIso y))
    let ψ : ChartPlane → ChartPlane := fun z => chartComplexIso.symm (e.symm (chartComplexIso z))
    let σ' : ChartPlane → ℝ := fun z => √(A (ψ z)).det
    let u' : ChartPlane → ℝ := fun z => u (ψ z)
    coordinateDivergence (fun y => WithLp.toLp 2
        (A y *ᵥ fun j => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ j))) x = 0 ↔
      Δ (fun z => √(σ' z) * u' z) (φ x) =
        liouvillePotential σ' (φ x) * (√(σ' (φ x)) * u' (φ x)) := by
  intro φ ψ σ' u'
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by simp [φ, ψ]
  have hpos : 0 < σ' (φ x) := by
    simp only [σ', hψφ]
    exact Real.sqrt_pos.2 (hApos x hx).det_pos
  rw [coordinateDivergence_conjChart_eq_liouville hU hA hApos he heU hN hu hx,
    mul_eq_zero, or_iff_right (hN x hx).1.ne', mul_eq_zero,
    or_iff_right (Real.sqrt_pos.2 hpos).ne', sub_eq_zero]

section Surface

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- **Interior bridge.** Near each interior point `q` of a closed chart core, a smooth
conductivity density `C` has an isothermal coordinate `e` for its determinant-one part
(from `exists_smooth_normalizedConductivityChart`), and in the real chart
`φ = chartComplexIso⁻¹ ∘ e ∘ chartComplexIso` the A.1 equation `div (C ∇u) = 0` becomes the
Schrödinger equation `Δ w = q w` for `w = √σ' (u ∘ φ⁻¹)`, `σ' = √det C ∘ φ⁻¹`,
`q = liouvillePotential σ'`. -/
theorem SurfaceConductivityDensity.exists_isothermalChart_schrodinger
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) (i : ι) {q : ChartPlane}
    (hq : q ∈ interior (c i).coordinateClosure) :
    ∃ U : Set ChartPlane, IsOpen U ∧ q ∈ U ∧ U ⊆ (c i).coordinateClosure ∧
      ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
        ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U ∧
        (∀ y ∈ U, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
          0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (C.coeff i y) * Pᵀ) = 1) ∧
        ∀ u : ChartPlane → ℝ, ContDiffOn ℝ 2 u U → ∀ x ∈ U,
          let φ : ChartPlane → ChartPlane := fun y => chartComplexIso.symm (e (chartComplexIso y))
          let ψ : ChartPlane → ChartPlane :=
            fun z => chartComplexIso.symm (e.symm (chartComplexIso z))
          let σ' : ChartPlane → ℝ := fun z => √(C.coeff i (ψ z)).det
          let u' : ChartPlane → ℝ := fun z => u (ψ z)
          (coordinateDivergence (fun y => WithLp.toLp 2
              (C.coeff i y *ᵥ fun j => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ j))) x = 0 ↔
            Δ (fun z => √(σ' z) * u' z) (φ x) =
              liouvillePotential σ' (φ x) * (√(σ' (φ x)) * u' (φ x))) := by
  let κ := chartComplexIso
  let O : Set ℂ := κ.symm ⁻¹' interior (c i).coordinateClosure
  have hO : IsOpen O := isOpen_interior.preimage κ.symm.continuous
  have hqO : κ q ∈ O := by simpa [O, κ] using hq
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hqO
  have hball : ∀ z ∈ Metric.ball (κ q) r, κ.symm z ∈ (c i).coordinateClosure :=
    fun z hz => interior_subset (hrO hz)
  let A' : ℂ → Mat₂ := fun z => normalizedDensity (C.coeff i (κ.symm z))
  have hA' : ∀ k l, ContDiffOn ℝ ∞ (fun z => A' z k l) (Metric.ball (κ q) r) := fun k l =>
    (hC.normalized_contDiffOn i k l).comp κ.symm.contDiff.contDiffOn hball
  obtain ⟨s, hs, hsr, e, he1, he1', hes, hE⟩ := exists_smooth_normalizedConductivityChart hr hA'
    (fun z hz => (C.splitting i (hball z hz)).2.2.1)
    (fun z hz => (C.splitting i (hball z hz)).2.2.2)
  let U : Set ChartPlane := κ ⁻¹' Metric.ball (κ q) s
  have hU : IsOpen U := Metric.isOpen_ball.preimage κ.continuous
  have hUr : ∀ y ∈ U, κ y ∈ Metric.ball (κ q) r := fun y hy => Metric.ball_subset_ball hsr hy
  have hUsub : U ⊆ (c i).coordinateClosure := fun y hy => by
    simpa [κ] using hball _ (hUr y hy)
  have heU : ContDiffOn ℝ ∞ (fun y => e (κ y)) U :=
    hes.comp κ.contDiff.contDiffOn fun y hy => hy
  have hN : ∀ y ∈ U, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (C.coeff i y) * Pᵀ) = 1 := by
    intro y hy
    simpa [A', κ] using hE (κ y) hy
  refine ⟨U, hU, by simpa [U] using hs, hUsub, e, he1, he1', heU, hN, ?_⟩
  intro u hu x hx
  exact conductivity_eq_zero_iff_schrodinger_conjChart hU
    (fun k l => ((hC i k l).mono hUsub).of_le (by simp))
    (fun y hy => C.posDef i y (hUsub hy)) (he1.differentiable (by simp))
    (heU.of_le (by simp)) hN hu hx

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The equation-level bridge in a chart `e` given on an open set `U` with normalization on
`U ∩ (c i).coordinateClosure`: it holds on `U ∩ interior (c i).coordinateClosure`. -/
theorem SurfaceConductivityDensity.conductivity_eq_zero_iff_schrodinger_of_isothermal
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) (i : ι)
    {U : Set ChartPlane} (hU : IsOpen U) {e : ℂ ≃ₜ ℂ} (he : ContDiff ℝ 1 e)
    (heU : ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U)
    (hN : ∀ y ∈ U ∩ (c i).coordinateClosure,
      let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (C.coeff i y) * Pᵀ) = 1)
    {u : ChartPlane → ℝ} (hu : ContDiffOn ℝ 2 u (U ∩ interior (c i).coordinateClosure))
    {x : ChartPlane} (hx : x ∈ U ∩ interior (c i).coordinateClosure) :
    let φ : ChartPlane → ChartPlane := fun y => chartComplexIso.symm (e (chartComplexIso y))
    let ψ : ChartPlane → ChartPlane := fun z => chartComplexIso.symm (e.symm (chartComplexIso z))
    let σ' : ChartPlane → ℝ := fun z => √(C.coeff i (ψ z)).det
    let u' : ChartPlane → ℝ := fun z => u (ψ z)
    (coordinateDivergence (fun y => WithLp.toLp 2
        (C.coeff i y *ᵥ fun j => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ j))) x = 0 ↔
      Δ (fun z => √(σ' z) * u' z) (φ x) =
        liouvillePotential σ' (φ x) * (√(σ' (φ x)) * u' (φ x))) := by
  have hsub : U ∩ interior (c i).coordinateClosure ⊆ (c i).coordinateClosure :=
    fun y hy => interior_subset hy.2
  exact conductivity_eq_zero_iff_schrodinger_conjChart (hU.inter isOpen_interior)
    (fun k l => ((hC i k l).mono hsub).of_le (by simp))
    (fun y hy => C.posDef i y (hsub hy)) (he.differentiable (by simp))
    ((heU.mono inter_subset_left).of_le (by simp))
    (fun y hy => hN y ⟨hy.1, hsub hy⟩) hu hx

/-- **Boundary bridge.** At an inner boundary point, the boundary isothermal chart of the
determinant-one part of a smooth density `C`
(`exists_smooth_isothermalChart_at_innerBoundary`) turns the A.1 equation into the
Schrödinger equation on the part of its domain interior to the chart core. -/
theorem SurfaceConductivityDensity.exists_isothermalChart_schrodinger_at_innerBoundary
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) (i : ι)
    (hci : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {p : M} (hp : p ∈ (c i).innerSource)
    (hpb : p ∈ (𝓡∂ 2).boundary M) :
    ∃ U : Set ChartPlane, IsOpen U ∧ ((c i).chart p).val ∈ U ∧
      ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
        ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U ∧
        (∀ y ∈ U ∩ (c i).coordinateClosure,
          let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
          0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (C.coeff i y) * Pᵀ) = 1) ∧
        ∀ u : ChartPlane → ℝ, ContDiffOn ℝ 2 u (U ∩ interior (c i).coordinateClosure) →
          ∀ x ∈ U ∩ interior (c i).coordinateClosure,
          let φ : ChartPlane → ChartPlane := fun y => chartComplexIso.symm (e (chartComplexIso y))
          let ψ : ChartPlane → ChartPlane :=
            fun z => chartComplexIso.symm (e.symm (chartComplexIso z))
          let σ' : ChartPlane → ℝ := fun z => √(C.coeff i (ψ z)).det
          let u' : ChartPlane → ℝ := fun z => u (ψ z)
          (coordinateDivergence (fun y => WithLp.toLp 2
              (C.coeff i y *ᵥ fun j => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ j))) x = 0 ↔
            Δ (fun z => √(σ' z) * u' z) (φ x) =
              liouvillePotential σ' (φ x) * (√(σ' (φ x)) * u' (φ x))) := by
  obtain ⟨U, hU, hqU, e, he1, he1', heU, hN⟩ :=
    (c i).exists_smooth_isothermalChart_at_innerBoundary hci p hp hpb
      (A := fun y => normalizedDensity (C.coeff i y)) (hC.normalized_contDiffOn i)
      (fun y hy => (C.splitting i hy).2.2.1) (fun y hy => (C.splitting i hy).2.2.2)
  refine ⟨U, hU, hqU, e, he1, he1', heU, hN, fun u hu x hx => ?_⟩
  exact C.conductivity_eq_zero_iff_schrodinger_of_isothermal hC i hU he1 heU hN hu hx

end Surface

end PLaplaceGenus

#print axioms PLaplaceGenus.euclideanJacobian_conj_chart
#print axioms PLaplaceGenus.contDiffAt_conj_chart_symm
#print axioms PLaplaceGenus.contDiffAt_comp_conj_chart_symm
#print axioms PLaplaceGenus.coordinateDivergence_conjChart_eq_liouville
#print axioms PLaplaceGenus.conductivity_eq_zero_iff_schrodinger_conjChart
#print axioms PLaplaceGenus.SurfaceConductivityDensity.exists_isothermalChart_schrodinger
#print axioms PLaplaceGenus.SurfaceConductivityDensity.conductivity_eq_zero_iff_schrodinger_of_isothermal
#print axioms PLaplaceGenus.SurfaceConductivityDensity.exists_isothermalChart_schrodinger_at_innerBoundary
