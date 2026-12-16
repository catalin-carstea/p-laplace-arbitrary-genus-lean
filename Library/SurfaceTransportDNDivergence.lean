import SurfaceTransportDNEquation
import IsothermalLiouvilleBridge
import BoundaryMeasureIdentity

/-!
# Transport along the push-in: from `∂ ∂̄` in isothermal charts to `div (N ∇ ·)` (B5 step 1.3)

The M-side equations of Lemmas 9 and 11 are written in the surface charts `c k`:
`chartDivergence (N_k ∇ u_k) = q_k u_k` (`chartPotential`). The pulled back solutions of
`SurfaceTransportDNEquation` are known in isothermal charts `e` of `N` (the atlas of the
conformal interior), in the form `∂ ∂̄ G = Q̃ G`. This file converts between the two.

* `chartDivergence_mulVec_chartGrad_eq` : `chartDivergence` vs `coordinateDivergence`.
* `chartDivergence_isothermal_eq_four_dz_dzbar` (planar) : for a determinant-one density `A`
  normalized by `e` on an open set, and `u` real `C²`,
  `div (A ∇u)(q) = det P(q) · re (4 ∂ ∂̄ G)(e q)` with `G = u ∘ e⁻¹` (complexified) and `P` the
  real Jacobian of `e`.
* `four_dz_dzbar_re_comp` / `_im_comp` : `re (4 ∂ ∂̄ G) = 4 ∂ ∂̄ (re G)` (`ℝ`-linearity).
* `IsothermalChartData.chartDivergence_re_eq` / `_im_eq` : the surface form on `M`, for a complex
  `C^∞` function `u : M → ℂ` and an isothermal chart datum `D` of `N`.
* `IsothermalChartData.chartDivergence_re_of_dz_dzbar_eq` : if `∂ ∂̄ G = Q̃ G` at `e q` with `Q̃`
  real there, then `div (N_k ∇ (re u)_k)(q) = 4 det P(q) Q̃ · (re u)_k(q)`, and the same for `im`.
-/

open Set Filter Function TopologicalSpace Metric Complex Matrix
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

theorem chartDivergence_mulVec_chartGrad_eq (A : ChartPlane → Mat₂) (u : ChartPlane → ℝ)
    (q : ChartPlane) :
    chartDivergence (fun y => A y *ᵥ chartGrad u y) q =
      coordinateDivergence (fun y => WithLp.toLp 2
        (A y *ᵥ fun j => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ j))) q := by
  rw [coordinateDivergence_eq_sum, chartDivergence]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [EuclideanSpace.basisFun_apply]
  rfl

/-- **Planar bridge.** -/
theorem chartDivergence_isothermal_eq_four_dz_dzbar {W : Set ChartPlane} (hW : IsOpen W)
    {A : ChartPlane → Mat₂} (hA : ∀ i j, ContDiffOn ℝ 2 (fun y => A y i j) W)
    (hApos : ∀ y ∈ W, (A y).PosDef) (hAdet : ∀ y ∈ W, (A y).det = 1)
    {e : ℂ ≃ₜ ℂ} (he : Differentiable ℝ e)
    (heW : ContDiffOn ℝ 2 (fun y => e (chartComplexIso y)) W)
    (hN : ∀ y ∈ W, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * A y * Pᵀ) = 1)
    {u : ChartPlane → ℝ} (hu : ContDiffOn ℝ 2 u W) {q : ChartPlane} (hq : q ∈ W) :
    chartDivergence (fun y => A y *ᵥ chartGrad u y) q =
      (complexRealJacobian (fderiv ℝ e (chartComplexIso q))).det *
        (4 * dz (dzbar (fun z => (u (chartComplexIso.symm (e.symm z)) : ℂ)))
          (e (chartComplexIso q))).re := by
  have hnorm : ∀ y ∈ W, normalizedDensity (A y) = A y := fun y hy => by
    simp [normalizedDensity, hAdet y hy]
  have hN' : ∀ y ∈ W, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (A y) * Pᵀ) = 1 := by
    intro y hy
    rw [hnorm y hy]
    exact hN y hy
  have key := coordinateDivergence_conjChart_eq_liouville hW hA hApos he heW hN' hu hq
  simp only at key
  rw [chartDivergence_mulVec_chartGrad_eq, key]
  set ψ : ChartPlane → ChartPlane := fun z => chartComplexIso.symm (e.symm (chartComplexIso z))
    with hψdef
  set φq := chartComplexIso.symm (e (chartComplexIso q)) with hφq
  change _ * (√(√(A (ψ φq)).det) * (Laplacian.laplacian (fun z => √(√(A (ψ z)).det) * u (ψ z)) φq -
    liouvillePotential (fun z => √(A (ψ z)).det) φq * (√(√(A (ψ φq)).det) * u (ψ φq)))) = _
  have hψφ : ψ φq = q := by simp [hψdef, hφq]
  have hψc : Continuous ψ :=
    chartComplexIso.symm.continuous.comp (e.symm.continuous.comp chartComplexIso.continuous)
  have hψW : ∀ᶠ z in 𝓝 φq, ψ z ∈ W :=
    hψc.continuousAt.preimage_mem_nhds (by rw [hψφ]; exact hW.mem_nhds hq)
  have hs1 : (fun z => √(√(A (ψ z)).det)) =ᶠ[𝓝 φq] fun _ => (1 : ℝ) := by
    filter_upwards [hψW] with z hz
    simp [hAdet _ hz]
  have hsu : (fun z => √(√(A (ψ z)).det) * u (ψ z)) =ᶠ[𝓝 φq] fun z => u (ψ z) := by
    filter_upwards [hψW] with z hz
    simp [hAdet _ hz]
  have hL1 : Laplacian.laplacian (fun z => √(√(A (ψ z)).det)) φq = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hs1).eq_of_nhds]
    simp
  have hL2 := (InnerProductSpace.laplacian_congr_nhds hsu).eq_of_nhds
  have hσq : √(√(A (ψ φq)).det) = 1 := by simp [hψφ, hAdet q hq]
  simp only [liouvillePotential, hL1, hL2, hσq, zero_div, zero_mul, sub_zero, one_mul]
  congr 1
  -- the Laplacian in complex coordinates
  have hdet : ∀ y ∈ W, (complexRealJacobian (fderiv ℝ e (chartComplexIso y))).det ≠ 0 :=
    fun y hy => (hN y hy).1.ne'
  have hu' : ContDiffAt ℝ 2 (fun z => u (ψ z)) φq :=
    contDiffAt_comp_conj_chart_symm hW he heW hdet hu hq
  set w := e (chartComplexIso q) with hw
  have hwφ : chartComplexIso.symm w = φq := rfl
  have hG : (fun z => (u (chartComplexIso.symm (e.symm z)) : ℂ)) =
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ ((fun z => u (ψ z)) ∘ chartComplexIso.symm) := by
    funext z
    simp [hψdef]
  have hu'' : ContDiffAt ℝ 2 ((fun z => u (ψ z)) ∘ chartComplexIso.symm) w := by
    refine ContDiffAt.comp w ?_ chartComplexIso.symm.contDiff.contDiffAt
    rw [hwφ]; exact hu'
  have hGc : ContDiffAt ℝ 2 (fun z => (u (chartComplexIso.symm (e.symm z)) : ℂ)) w := by
    rw [hG]; exact Complex.ofRealCLM.contDiff.contDiffAt.comp w hu''
  rw [four_dz_dzbar_eq_laplacian hGc, hG, hu''.laplacian_CLM_comp_left]
  have hiso := TauCeti.laplacian_comp_linearIsometryEquiv_right chartComplexIso.symm
    (fun z => u (ψ z))
  simp only [Function.comp_apply, hiso, hwφ, Complex.ofRealCLM_apply, Complex.ofReal_re]

/-- `re (4 ∂ ∂̄ G) = re (4 ∂ ∂̄ (re G))`. -/
theorem four_dz_dzbar_re_comp {G : ℂ → ℂ} {w : ℂ} (hG : ContDiffAt ℝ 2 G w) :
    (4 * dz (dzbar (fun z => ((G z).re : ℂ))) w).re = (4 * dz (dzbar G) w).re := by
  have hR : ContDiffAt ℝ 2 ((Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ G) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w hG
  have hRc : ContDiffAt ℝ 2 ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ ((Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ G))
      w := Complex.ofRealCLM.contDiff.contDiffAt.comp w hR
  have e1 : (fun z => ((G z).re : ℂ)) =
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ ((Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ G) := by
    funext z; simp
  rw [e1, four_dz_dzbar_eq_laplacian hRc, four_dz_dzbar_eq_laplacian hG,
    hR.laplacian_CLM_comp_left, Function.comp_apply, hG.laplacian_CLM_comp_left]
  simp

/-- `re (4 ∂ ∂̄ (im G)) = im (4 ∂ ∂̄ G)`. -/
theorem four_dz_dzbar_im_comp {G : ℂ → ℂ} {w : ℂ} (hG : ContDiffAt ℝ 2 G w) :
    (4 * dz (dzbar (fun z => ((G z).im : ℂ))) w).re = (4 * dz (dzbar G) w).im := by
  have hR : ContDiffAt ℝ 2 ((Complex.imCLM : ℂ →L[ℝ] ℝ) ∘ G) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w hG
  have hRc : ContDiffAt ℝ 2 ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ ((Complex.imCLM : ℂ →L[ℝ] ℝ) ∘ G))
      w := Complex.ofRealCLM.contDiff.contDiffAt.comp w hR
  have e1 : (fun z => ((G z).im : ℂ)) =
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ ((Complex.imCLM : ℂ →L[ℝ] ℝ) ∘ G) := by
    funext z; simp
  rw [e1, four_dz_dzbar_eq_laplacian hRc, four_dz_dzbar_eq_laplacian hG,
    hR.laplacian_CLM_comp_left, Function.comp_apply, hG.laplacian_CLM_comp_left]
  simp

/-! ### On the surface -/

section Surface

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

namespace IsothermalChartData

variable {N : InteriorConformalDensity c} (D : IsothermalChartData N)

/-- The complex isothermal reading `z ↦ u (chart⁻¹ z)` of a function on `M` in the chart `D`
(the reading in the atlas chart `ConformalInterior.isothermalChart hA N D`). -/
def reading (u : M → ℂ) (z : ℂ) : ℂ :=
  u ((c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z)))

theorem reading_apply_map (u : M → ℂ) (q : ChartPlane) :
    D.reading u (D.map (chartComplexIso q)) = u ((c D.idx).coordinates.symm q) := by
  simp [reading]

/-- **Surface bridge for a real function.** -/
theorem chartDivergence_eq_real (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {u : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) {q : ChartPlane}
    (hq : chartComplexIso q ∈ ball D.center D.radius) :
    chartDivergence (fun y => N.coeff D.idx y *ᵥ chartGrad (u ∘ (c D.idx).coordinates.symm) y) q =
      (complexRealJacobian (fderiv ℝ D.map (chartComplexIso q))).det *
        (4 * dz (dzbar (fun z => (u ((c D.idx).coordinates.symm
          (chartComplexIso.symm (D.map.symm z))) : ℂ))) (D.map (chartComplexIso q))).re := by
  set W : Set ChartPlane := chartComplexIso ⁻¹' ball D.center D.radius with hWdef
  have hWo : IsOpen W := isOpen_ball.preimage chartComplexIso.continuous
  have hWd : W ⊆ ((c D.idx).domain : Set ChartPlane) := fun y hy => by
    have := D.ball_subset _ hy
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  have hA : ∀ i j, ContDiffOn ℝ 2 (fun y => N.coeff D.idx y i j) W := fun i j =>
    ((N.contDiffOn D.idx i j).mono hWd).of_le (by simp)
  have he : Differentiable ℝ D.map := D.contDiff_map.differentiable (by norm_num)
  have heW : ContDiffOn ℝ 2 (fun y => D.map (chartComplexIso y)) W :=
    (D.contDiffOn_map.comp chartComplexIso.contDiff.contDiffOn (fun y hy => hy)).of_le (by simp)
  have hu' : ContDiffOn ℝ 2 (u ∘ (c D.idx).coordinates.symm) W := fun y hy =>
    ((contDiffAt_coordinateReading hc hu (hWd hy)).of_le (by simp)).contDiffWithinAt
  exact chartDivergence_isothermal_eq_four_dz_dzbar hWo hA (fun y hy => N.posDef _ _ (hWd hy))
    (fun y hy => N.det_eq_one _ _ (hWd hy)) he heW (fun y hy => D.isothermal_coord hy) hu' hq

theorem contDiffAt_reading (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {u : M → ℂ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u) {q : ChartPlane}
    (hq : chartComplexIso q ∈ ball D.center D.radius) :
    ContDiffAt ℝ 2 (D.reading u) (D.map (chartComplexIso q)) := by
  set W : Set ChartPlane := chartComplexIso ⁻¹' ball D.center D.radius with hWdef
  have hWo : IsOpen W := isOpen_ball.preimage chartComplexIso.continuous
  have hWd : W ⊆ ((c D.idx).domain : Set ChartPlane) := fun y hy => by
    have := D.ball_subset _ hy
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  have he : Differentiable ℝ D.map := D.contDiff_map.differentiable (by norm_num)
  have heW : ContDiffOn ℝ 2 (fun y => D.map (chartComplexIso y)) W :=
    (D.contDiffOn_map.comp chartComplexIso.contDiff.contDiffOn (fun y hy => hy)).of_le (by simp)
  have hdet : ∀ y ∈ W, (complexRealJacobian (fderiv ℝ D.map (chartComplexIso y))).det ≠ 0 :=
    fun y hy => (D.isothermal_coord hy).1.ne'
  have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (u x).re) :=
    Complex.reCLM.contDiff.comp_contMDiff hu
  have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (u x).im) :=
    Complex.imCLM.contDiff.comp_contMDiff hu
  have hU : ContDiffOn ℝ 2 (u ∘ (c D.idx).coordinates.symm) W := by
    have h1 : ContDiffOn ℝ 2 ((fun x => (u x).re) ∘ (c D.idx).coordinates.symm) W := fun y hy =>
      ((contDiffAt_coordinateReading hc hre (hWd hy)).of_le (by simp)).contDiffWithinAt
    have h2 : ContDiffOn ℝ 2 ((fun x => (u x).im) ∘ (c D.idx).coordinates.symm) W := fun y hy =>
      ((contDiffAt_coordinateReading hc him (hWd hy)).of_le (by simp)).contDiffWithinAt
    have h3 := (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn h2).mul
        (contDiffOn_const (c := Complex.I)))
    refine h3.congr fun y _ => ?_
    simp [Complex.re_add_im]
  have h := contDiffAt_comp_conj_chart_symm hWo he heW hdet hU hq
  have h' := h.comp (D.map (chartComplexIso q)) (chartComplexIso.symm.contDiff.contDiffAt)
  refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
  simp [reading]

/-- **Surface bridge, real part.** For `u : M → ℂ` smooth, in the surface chart `k = D.idx`,
`div (N_k ∇ (re u)_k)(q) = det P(q) · re (4 ∂ ∂̄ G)(e q)` with `G` the isothermal reading of `u`. -/
theorem chartDivergence_re_eq (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {u : M → ℂ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u) {q : ChartPlane}
    (hq : chartComplexIso q ∈ ball D.center D.radius) :
    chartDivergence (fun y => N.coeff D.idx y *ᵥ
        chartGrad ((fun x => (u x).re) ∘ (c D.idx).coordinates.symm) y) q =
      (complexRealJacobian (fderiv ℝ D.map (chartComplexIso q))).det *
        (4 * dz (dzbar (D.reading u)) (D.map (chartComplexIso q))).re := by
  have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (u x).re) :=
    Complex.reCLM.contDiff.comp_contMDiff hu
  rw [D.chartDivergence_eq_real hc hre hq,
    ← four_dz_dzbar_re_comp (D.contDiffAt_reading hc hu hq)]
  rfl

/-- **Surface bridge, imaginary part.** -/
theorem chartDivergence_im_eq (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {u : M → ℂ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u) {q : ChartPlane}
    (hq : chartComplexIso q ∈ ball D.center D.radius) :
    chartDivergence (fun y => N.coeff D.idx y *ᵥ
        chartGrad ((fun x => (u x).im) ∘ (c D.idx).coordinates.symm) y) q =
      (complexRealJacobian (fderiv ℝ D.map (chartComplexIso q))).det *
        (4 * dz (dzbar (D.reading u)) (D.map (chartComplexIso q))).im := by
  have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (u x).im) :=
    Complex.imCLM.contDiff.comp_contMDiff hu
  rw [D.chartDivergence_eq_real hc him hq,
    ← four_dz_dzbar_im_comp (D.contDiffAt_reading hc hu hq)]
  rfl

/-- **The equation in the surface chart.** If the isothermal reading `G` of `u` solves
`∂ ∂̄ G = Q̃ G` at `e q`, with `Q̃` real there, then in the surface chart `k = D.idx`
`div (N_k ∇ (re u)_k)(q) = (4 det P(q) Q̃) (re u)_k(q)`, and the same for `im u`. -/
theorem chartDivergence_of_dz_dzbar_eq (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {u : M → ℂ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u) {q : ChartPlane}
    (hq : chartComplexIso q ∈ ball D.center D.radius) {Qt : ℂ}
    (heq : dz (dzbar (D.reading u)) (D.map (chartComplexIso q)) =
      Qt * D.reading u (D.map (chartComplexIso q))) (hQt : Qt.im = 0) :
    chartDivergence (fun y => N.coeff D.idx y *ᵥ
        chartGrad ((fun x => (u x).re) ∘ (c D.idx).coordinates.symm) y) q =
      (4 * (complexRealJacobian (fderiv ℝ D.map (chartComplexIso q))).det * Qt.re) *
        (u ((c D.idx).coordinates.symm q)).re ∧
    chartDivergence (fun y => N.coeff D.idx y *ᵥ
        chartGrad ((fun x => (u x).im) ∘ (c D.idx).coordinates.symm) y) q =
      (4 * (complexRealJacobian (fderiv ℝ D.map (chartComplexIso q))).det * Qt.re) *
        (u ((c D.idx).coordinates.symm q)).im := by
  rw [D.chartDivergence_re_eq hc hu hq, D.chartDivergence_im_eq hc hu hq, heq,
    D.reading_apply_map]
  constructor
  · simp only [Complex.mul_re, Complex.mul_im, hQt]
    norm_num
    ring
  · simp only [Complex.mul_re, Complex.mul_im, hQt]
    norm_num
    ring

end IsothermalChartData

/-- **Inverse Liouville transform in a chart.** If `C = s² N` and `u` solves
`div(N_k ∇u) = (div(N_k ∇s)/s) u` at an interior chart point, then `v = u / s` solves
`div(C_k ∇v) = 0` there (converse of `chartDivergence_conformalProduct`). -/
theorem chartDivergence_conformalQuotient (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s u : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hspos : ∀ x, 0 < s x) {C : SurfaceConductivityDensity c} (hC : C.IsScalarMultiple N s)
    {k : ι} {q : ChartPlane} (hq : q ∈ (c k).domain)
    (hdiv : chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector u (c k) x) q =
      chartPotential N s k q * u ((c k).coordinates.symm q)) :
    chartDivergence (fun x => C.coeff k x *ᵥ
      surfaceChartCovector (fun y => u y / s y) (c k) x) q = 0 := by
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => u y / s y) :=
    hu.div₀ hs fun x => (hspos x).ne'
  let S : ChartPlane → ℝ := s ∘ (c k).coordinates.symm
  let W : ChartPlane → ℝ := (fun y => u y / s y) ∘ (c k).coordinates.symm
  let Uc : ChartPlane → ℝ := u ∘ (c k).coordinates.symm
  have hn : ((c k).domain : Set ChartPlane) ∈ 𝓝 q := (c k).domain.isOpen.mem_nhds hq
  have hSW : (fun y => S y * W y) = Uc := by
    funext y
    simp only [S, W, Uc, Function.comp_apply]
    field_simp [(hspos _).ne']
  have e1 : (fun x => N.coeff k x *ᵥ surfaceChartCovector u (c k) x) =ᶠ[𝓝 q]
      fun x => N.coeff k x *ᵥ chartGrad (fun y => S y * W y) x := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hu hx, hSW]
  have e2 : (fun x => N.coeff k x *ᵥ surfaceChartCovector s (c k) x) =ᶠ[𝓝 q]
      fun x => N.coeff k x *ᵥ chartGrad S x := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hs hx]
  have e3 : (fun x => C.coeff k x *ᵥ surfaceChartCovector (fun y => u y / s y) (c k) x) =ᶠ[𝓝 q]
      fun x => S x ^ 2 • (N.coeff k x *ᵥ chartGrad W x) := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hv hx,
      hC k x ((c k).domain_subset_coordinateClosure (hc k) hx), smul_mulVec]
    rfl
  have hncl : (c k).coordinateClosure ∈ 𝓝 q :=
    mem_of_superset hn ((c k).domain_subset_coordinateClosure (hc k))
  have hA : ∀ i j, DifferentiableAt ℝ (fun x => N.coeff k x i j) q := fun i j =>
    ((hN k i j).differentiableOn (by simp) q
      ((c k).domain_subset_coordinateClosure (hc k) hq)).differentiableAt hncl
  have hsymm : (N.coeff k q)ᵀ = N.coeff k q := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (N.posDef k q ((c k).domain_subset_coordinateClosure (hc k) hq)).isHermitian
  have hS : ContDiffAt ℝ 2 S q := (contDiffAt_coordinateReading hc hs hq).of_le (by simp)
  have hW : ContDiffAt ℝ 2 W q := (contDiffAt_coordinateReading hc hv hq).of_le (by simp)
  have L := chartDivergence_liouville hA hsymm hS hW
  rw [← chartDivergence_congr e3, ← chartDivergence_congr e2, ← chartDivergence_congr e1,
    hdiv, chartPotential] at L
  have hs0 : S q ≠ 0 := (hspos _).ne'
  have hUq : u ((c k).coordinates.symm q) = S q * W q := by
    have := congrFun hSW q
    simp only [Uc, Function.comp_apply] at this
    exact this.symm
  have hsq : s ((c k).coordinates.symm q) = S q := rfl
  rw [hUq, hsq] at L
  field_simp at L
  linarith

end Surface

/-! ### End to end: a solution on `Y` gives a solution in the surface charts of `M` -/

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

/-- The isothermal reading on `M` of the pull-back `u ∘ ψ` agrees near `eX x` with the
transported `Y`-reading `(u ∘ eY⁻¹) ∘ τ`. -/
theorem reading_pullback_eventuallyEq
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (u : ConformalOpen hA Q → ℂ) (D : IsothermalChartData N)
    (hne : Nonempty (surfaceInteriorOpens M)) {x : ConformalInterior hA N}
    (hxD : x.val ∈ D.chartSource) {eY : OpenPartialHomeomorph (ConformalOpen hA Q) ℂ}
    (heY : eY ∈ atlas ℂ (ConformalOpen hA Q)) (hy : embedY hA N hU x ∈ eY.source) :
    let eX := ConformalInterior.isothermalChart hA N D hne
    (u ∘ eY.symm) ∘ (eY ∘ embedY hA N hU ∘ eX.symm) =ᶠ[𝓝 (eX x)]
      D.reading (fun y => u (toY hA hU y)) := by
  intro eX
  have heX : eX ∈ atlas ℂ (ConformalInterior hA N) := ⟨D, hne, rfl⟩
  have hx : x ∈ eX.source := by
    rw [ConformalInterior.isothermalChart_source]; exact hxD
  have hΦ := mdifferentiable_embedY hA hψ hinj hint hbij hor N hU hQ
  have h1 := chartReading_comp_eventuallyEq hΦ heX heY hx hy u
  have h2 : ∀ᶠ z in 𝓝 (eX x), z ∈ eX.target := eX.open_target.mem_nhds (eX.map_source hx)
  filter_upwards [h1, h2] with z hz hzt
  rw [hz]
  have hv := (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).subtypeRestr_symm_apply hne hzt
  simp only [Function.comp_apply] at hv
  simp only [Function.comp_apply, embedY, IsothermalChartData.reading]
  congr 2

/-- **End-to-end transport of the equation.** Let `u : Y → ℂ` with `u ∘ ψ` smooth on `M`, let
`eY` be an atlas chart of `Y` at `ψ x` in which the reading `u ∘ eY⁻¹` is `C²` and solves
`∂ ∂̄ (u ∘ eY⁻¹) = Qc (u ∘ eY⁻¹)` at `eY (ψ x)` with `Qc` real there, and let `D` be an
isothermal chart datum of `N` at `x` (surface chart `k = D.idx`, `q = coordinates x`). Then
`re (u ∘ ψ)` and `im (u ∘ ψ)` solve `div (N_k ∇ ·)(q) = q_k(q) ·` in the surface chart, with
`q_k(q) = 4 det P(q) |τ'|² Qc`, `τ = eY ∘ ψ ∘ eX⁻¹`. -/
theorem chartDivergence_pullback_of_dz_dzbar_eq
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (u : ConformalOpen hA Q → ℂ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun y => u (toY hA hU y)))
    (D : IsothermalChartData N) (hne : Nonempty (surfaceInteriorOpens M))
    {x : ConformalInterior hA N} (hxD : x.val ∈ D.chartSource)
    {eY : OpenPartialHomeomorph (ConformalOpen hA Q) ℂ}
    (heY : eY ∈ atlas ℂ (ConformalOpen hA Q)) (hy : embedY hA N hU x ∈ eY.source)
    {Qc : ℂ → ℂ} (hUc : ContDiffAt ℝ 2 (u ∘ eY.symm) (eY (embedY hA N hU x)))
    (heq : dz (dzbar (u ∘ eY.symm)) (eY (embedY hA N hU x)) =
      Qc (eY (embedY hA N hU x)) * (u ∘ eY.symm) (eY (embedY hA N hU x)))
    (hQreal : (Qc (eY (embedY hA N hU x))).im = 0) :
    let eX := ConformalInterior.isothermalChart hA N D hne
    let τ := eY ∘ embedY hA N hU ∘ eX.symm
    let q := (c D.idx).coordinates x.val
    let qk := 4 * (complexRealJacobian (fderiv ℝ D.map (chartComplexIso q))).det *
      (deriv τ (eX x) * conj (deriv τ (eX x)) * Qc (eY (embedY hA N hU x))).re
    chartDivergence (fun y => N.coeff D.idx y *ᵥ
        chartGrad ((fun x => (u (toY hA hU x)).re) ∘ (c D.idx).coordinates.symm) y) q =
      qk * (u (toY hA hU ((c D.idx).coordinates.symm q))).re ∧
    chartDivergence (fun y => N.coeff D.idx y *ᵥ
        chartGrad ((fun x => (u (toY hA hU x)).im) ∘ (c D.idx).coordinates.symm) y) q =
      qk * (u (toY hA hU ((c D.idx).coordinates.symm q))).im := by
  intro eX τ q qk
  have heX : eX ∈ atlas ℂ (ConformalInterior hA N) := ⟨D, hne, rfl⟩
  have hx : x ∈ eX.source := by
    rw [ConformalInterior.isothermalChart_source]; exact hxD
  obtain ⟨-, hpull⟩ := dz_dzbar_pullback hA hψ hinj hint hbij hor N hU hQ heX heY hx hy hUc heq
  have hev := reading_pullback_eventuallyEq hA hψ hinj hint hbij hor N hU hQ u D hne hxD heY hy
  have hxq : eX x = D.map (chartComplexIso q) := rfl
  have hval : D.reading (fun y => u (toY hA hU y)) (eX x) = (u ∘ eY.symm ∘ τ) (eX x) :=
    hev.eq_of_nhds.symm
  have hdzbar : dzbar ((u ∘ eY.symm) ∘ τ) =ᶠ[𝓝 (eX x)]
      dzbar (D.reading (fun y => u (toY hA hU y))) :=
    hev.eventuallyEq_nhds.mono fun z hz => dzbar_congr hz
  have heqM : dz (dzbar (D.reading (fun y => u (toY hA hU y)))) (D.map (chartComplexIso q)) =
      (deriv τ (eX x) * conj (deriv τ (eX x)) * Qc (eY (embedY hA N hU x))) *
        D.reading (fun y => u (toY hA hU y)) (D.map (chartComplexIso q)) := by
    rw [← hxq, ← dz_congr hdzbar, hval]
    have ht : τ (eX x) = eY (embedY hA N hU x) := chartTransition_apply hx
    rw [hpull, ← ht]
    rfl
  have hQt : (deriv τ (eX x) * conj (deriv τ (eX x)) * Qc (eY (embedY hA N hU x))).im = 0 := by
    rw [Complex.mul_conj, Complex.mul_im]
    simp [hQreal]
  have hq : chartComplexIso q ∈ ball D.center D.radius := hxD.2
  have h := D.chartDivergence_of_dz_dzbar_eq hA.mem_atlas hu hq heqM hQt
  simpa only [qk, mul_assoc] using h

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.chartDivergence_isothermal_eq_four_dz_dzbar
#print axioms PLaplaceGenus.four_dz_dzbar_re_comp
#print axioms PLaplaceGenus.four_dz_dzbar_im_comp
#print axioms PLaplaceGenus.IsothermalChartData.chartDivergence_eq_real
#print axioms PLaplaceGenus.IsothermalChartData.contDiffAt_reading
#print axioms PLaplaceGenus.IsothermalChartData.chartDivergence_re_eq
#print axioms PLaplaceGenus.IsothermalChartData.chartDivergence_im_eq
#print axioms PLaplaceGenus.IsothermalChartData.chartDivergence_of_dz_dzbar_eq
#print axioms PLaplaceGenus.chartDivergence_conformalQuotient
#print axioms PLaplaceGenus.SurfacePushIn.reading_pullback_eventuallyEq
#print axioms PLaplaceGenus.SurfacePushIn.chartDivergence_pullback_of_dz_dzbar_eq
