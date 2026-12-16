import SurfaceFlatImmersionRank
import SurfaceFlatImmersionVoltage
import SurfaceInteriorTestTrace

noncomputable section

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal ContDiff Manifold Topology BigOperators Matrix

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A derivative in the dual frame of the developing coframe, represented
on a chart. The inverse matrix acts on the fixed developing basis vector. -/
def surfaceDevelopingDualChartDerivative (κ : M → E) (f : M → ℝ)
    (c : RelativelyCompactSurfaceChart M) (k : Fin 2) (q : E) : ℝ :=
  surfaceChartCovector f c q ⬝ᵥ ((surfaceDevelopingJacobian κ c q)⁻¹ *ᵥ Pi.single k 1)

/-- The positive area density of the developing pullback of Euclidean area. -/
def surfaceDevelopingAreaDensity (κ : M → E) (c : RelativelyCompactSurfaceChart M) (q : E) : ℝ :=
  |(surfaceDevelopingJacobian κ c q).det|

private theorem apply_eq_covector_dot (D : E →L[ℝ] ℝ) (v : E) :
    D v = (fun i => D (e i)) ⬝ᵥ WithLp.ofLp v := by
  have hre := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr] at hre
  have hh := congrArg D hre
  simpa only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using hh.symm

omit [T2Space M] in
theorem surfaceDevelopingDualChartDerivative_eq_fderiv
    (κ : M → E) {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (k : Fin 2) {q : E} (hq : q ∈ c.domain) :
    surfaceDevelopingDualChartDerivative κ f c k q =
      fderiv ℝ (f ∘ c.coordinates.symm) q
        (WithLp.toLp 2 ((surfaceDevelopingJacobian κ c q)⁻¹ *ᵥ Pi.single k 1)) := by
  rw [c.fderiv_coordinateWeight_eq_surfaceChartDifferential hc hf hq, apply_eq_covector_dot]
  rfl

theorem surfaceDevelopingDualChartDerivative_mul
    (κ : M → E) {f g : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (k : Fin 2) {q : E} (hq : q ∈ c.domain) :
    surfaceDevelopingDualChartDerivative κ (f * g) c k q =
      f (c.coordinates.symm q) * surfaceDevelopingDualChartDerivative κ g c k q +
        g (c.coordinates.symm q) * surfaceDevelopingDualChartDerivative κ f c k q := by
  rw [surfaceDevelopingDualChartDerivative_eq_fderiv κ (hf.mul hg) c hc k hq,
    surfaceDevelopingDualChartDerivative_eq_fderiv κ hf c hc k hq,
    surfaceDevelopingDualChartDerivative_eq_fderiv κ hg c hc k hq]
  have hd {u : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) :
      DifferentiableAt ℝ (u ∘ c.coordinates.symm) q := by
    have h := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff
      (fun _ : Unit => c) (fun _ => hc) hu ()
    exact ((h.mono (c.domain_subset_coordinateClosure hc) q hq).contDiffAt
      (c.domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
  rw [show (f * g) ∘ c.coordinates.symm =
    (f ∘ c.coordinates.symm) * (g ∘ c.coordinates.symm) from rfl,
    ((hd hf).hasFDerivAt.mul (hd hg).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply,
    Function.comp_apply, smul_eq_mul]

private theorem inverse_flatMetric_mulVec_covector (P : Mat₂) (hP : P.det ≠ 0) (b : Covector) :
    ((Pᵀ * 1 * P) : Mat₂)⁻¹ *ᵥ (Pᵀ *ᵥ b) = P⁻¹ *ᵥ b := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hInv : ((Pᵀ * 1 * P) : Mat₂)⁻¹ = P⁻¹ * P⁻¹ᵀ := by
    rw [Matrix.mul_one, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
  have hcancel : P⁻¹ᵀ *ᵥ (Pᵀ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv P hu, Matrix.transpose_one, Matrix.one_mulVec]
  rw [hInv, ← Matrix.mulVec_mulVec, hcancel]

private theorem sqrt_det_flatMetric (P : Mat₂) :
    Real.sqrt (((Pᵀ * 1 * P) : Mat₂).det) = |P.det| := by
  rw [Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose, ← pow_two, Real.sqrt_sq_eq_abs]

variable [Fintype ι] [CompactSpace M]
variable (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFin : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient

/-- The integral of a dual-frame derivative against adapted volume, assembled
using the original finite atlas and a subordinate partition. -/
def surfaceDevelopingDualIntegral (κ : M → E) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (f g : M → ℝ) (k : Fin 2) : ℝ :=
  ∑ j, ∫ q in ((c j).domain : Set E),
    (ρ j ((c j).coordinates.symm q) * surfaceDevelopingAreaDensity κ (c j) q) *
      (g ((c j).coordinates.symm q) * surfaceDevelopingDualChartDerivative κ f (c j) k q)

include hc horient in
/-- Each compactly supported interior derivative integrates to zero for the
actual area of the developing immersion. The proof uses the checked planar
Piola identity and the global weak flux identity. -/
theorem surfaceDevelopingDualIntegral_one_eq_zero
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (hdet : ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ (𝓡∂ 2).interior M)
    (k : Fin 2) : surfaceDevelopingDualIntegral c κ ρ f (fun _ => 1) k = 0 := by
  let b : Covector := Pi.single k (1 : ℝ)
  have hb : b ≠ 0 := by
    intro hz
    have := congrFun hz k
    simp [b] at this
  have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
  let g := surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hImm 1 hG
  have hg (j : ι) (q : E) (hq : q ∈ (c j).domain) :
      let P := euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)
      g.coeff j q = Pᵀ * 1 * P :=
    surfaceMetricInCharts_of_flatImmersion_coeff c hc horient κ hκ 1 hG
      (fun i x => surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv κ hκ hImm (c i) (hc i) x.2)
      j q hq
  obtain ⟨u, hu, _, _, hweak⟩ :=
    exists_surfaceAffineVoltage_flatWeakSolution c hc horient hcover oneLT twoFin
      κ hκ 1 hG b hb g hdet hg ρ hρ
  obtain ⟨w, hw, _⟩ := existsUnique_smoothAtlasSection c hc horient twoFin hf
  have hwT := surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection c hc horient twoFin oneLT
    (u := w) ⟨f, hf, hfc, hfs, hw⟩
  let ℓ (x : M) := innerSL ℝ (WithLp.toLp 2 b) (κ x)
  have hℓ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ℓ :=
    (innerSL ℝ (WithLp.toLp 2 b)).contDiff.contMDiff.comp hκ
  have hEq : surfaceDevelopingDualIntegral c κ ρ f (fun _ => 1) k =
      (a).metricFluxIntegral g.coeff (surfaceWeightedPartition c hc horient g (fun _ => 1) ρ hρ).weighted
        u.val w.val := by
    unfold surfaceDevelopingDualIntegral SobolevChartFamily.metricFluxIntegral
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [gradient_smoothAtlasSection_ae c hc horient twoFin hℓ u hu j,
      gradient_smoothAtlasSection_ae c hc horient twoFin hf w hw j,
      ae_restrict_mem (μ := (volume : Measure E)) (c j).domain.isOpen.measurableSet]
      with q hU hW hq
    let P := surfaceDevelopingJacobian κ (c j) q
    have heP : P = euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q) :=
      surfaceDevelopingJacobian_eq_fderiv κ hκ (c j) (hc j) hq
    have hP : P.det ≠ 0 := heP ▸ (hdet j q hq).ne'
    have hGq : g.coeff j q = Pᵀ * 1 * P := by rw [heP]; exact hg j q hq
    have hK := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hκ j
    have hκq : DifferentiableAt ℝ (κ ∘ (c j).coordinates.symm) q :=
      ((hK.mono ((c j).domain_subset_coordinateClosure (hc j)) q hq).contDiffAt
        ((c j).domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
    have hv := immersionAffineVoltage_covector hκq b
    change (fun i => fderiv ℝ (ℓ ∘ (c j).coordinates.symm) q (e i)) =
      (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q))ᵀ *ᵥ b at hv
    rw [(c j).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc j) hℓ hq, ← heP] at hv
    change (ρ j ((c j).coordinates.symm q) * |P.det|) *
      (1 * (surfaceChartCovector f (c j) q ⬝ᵥ (P⁻¹ *ᵥ b))) =
      (ρ j ((c j).coordinates.symm q) * 1) *
        fluxPair (2 : ℝ≥0∞).toReal (g.coeff j q)
          (WithLp.ofLp (W1p.gradient (u.val j) q)) (WithLp.ofLp (W1p.gradient (w.val j) q))
    rw [hU, hW, show surfaceChartCovector ℓ (c j) q = Pᵀ *ᵥ b from hv, hGq, fluxPair,
      inverse_flatMetric_mulVec_covector P hP, sqrt_det_flatMetric]
    norm_num
    ring
  exact hEq.trans (hweak w hwT)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingDualChartDerivative_eq_fderiv
#print axioms PLaplaceGenus.surfaceDevelopingDualChartDerivative_mul
#print axioms PLaplaceGenus.surfaceDevelopingDualIntegral_one_eq_zero
