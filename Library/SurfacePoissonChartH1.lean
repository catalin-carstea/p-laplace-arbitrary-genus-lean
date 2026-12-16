import SurfacePoissonChartEquation
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Zero
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal Manifold ContDiff BigOperators Distributions Gradient InnerProductSpace

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "E" => ChartPlane

/-- The surface Poisson equation in the form used by Tau Ceti's elliptic
regularity results. The local Sobolev test space is the entire closure
of the supported smooth tests. -/
theorem surfaceDensityPoisson_chart_energyFormH1
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (j : ι) :
    let Ω := (c j).domain
    let f (x : E) := -(Real.sqrt (reference.coeff j x).det * domainRead (c j).coordinateClosure (F.val j) x)
    ∀ w : W1p0 volume Ω 2,
      energyFormH1 (C.coeff j) 0 0 (u.val j) w.val =
        ∫ x in Ω, f x * W1p.value w.val x := by
  intro Ω f
  have hCore : closure (Ω : Set E) = (c j).coordinateClosure :=
    ((c j).coordinateClosure_eq_closure_domain (hc j)).symm
  have hK : IsCompact (closure (Ω : Set E)) := hCore ▸ (c j).isCompact_coordinateClosure
  have hCoe : ContinuousOn (C.coeff j) (closure (Ω : Set E)) := hCore ▸ C.continuousOn j
  have hCoeff : MemLp (fun x => energyIntegrand (C.coeff j x) 0 0) ⊤ (volume.restrict (Ω : Set E)) :=
    memLp_energyIntegrand_of_continuousOn (Omega := Ω) hK hCoe continuousOn_const continuousOn_const
  have hfC : ContinuousOn f (c j).coordinateClosure := by
    have hv : ContinuousOn (fun x => Real.sqrt (reference.coeff j x).det) (c j).coordinateClosure :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Real.continuous_sqrt.comp ((reference.continuousOn j).domRestrict.matrix_det))
    exact (hv.mul (continuousOn_domainRead _ (F.val j).toBoundedContinuousFunction)).neg
  have hf : MemLp f 2 (volume.restrict (Ω : Set E)) :=
    hfC.memLp_restrict_of_subset_isCompact (μ := volume) (c j).isCompact_coordinateClosure Ω.isOpen.measurableSet
      ((c j).domain_subset_coordinateClosure (hc j)) 2
  let A := energyFormH1L hCoeff (u.val j)
  let B : W1p volume Ω 2 →L[ℝ] ℝ := (innerSL ℝ (hf.toLp f)).comp W1p.valueL
  have hB (w : W1p volume Ω 2) : B w = ∫ x in Ω, f x * W1p.value w x := by
    change ⟪hf.toLp f, W1p.value w⟫_ℝ = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
    rfl
  have htest (φ : 𝓓(Ω, ℝ)) :
      A (W1p.ofTestFunctionₗ volume Ω 2 φ) = B (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
    let ψ := (φ : E → ℝ)
    let v := W1p.ofTestFunctionₗ volume Ω 2 φ
    have heq := surfaceDensityPoisson_chart_weakEquation hc horient reference C hcover ρ hρ F
      u hu j Ω Ω.isOpen Subset.rfl ψ φ.contDiff φ.tsupport_subset
    rw [show A v = energyFormH1 (C.coeff j) 0 0 (u.val j) v from energyFormH1L_apply hCoeff _ _,
      energyFormH1_zero_zero_eq_setIntegral, hB]
    calc
      _ = ∫ x in Ω, fderiv ℝ ψ x
          (WithLp.toLp 2 (C.coeff j x *ᵥ WithLp.ofLp (W1p.gradient (u.val j) x))) := by
        apply integral_congr_ae
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := (volume : Measure E)) 2 φ] with x hx
        erw [show W1p.gradient v = gradientTestFunctionLp 2 φ from W1p.gradient_ofTestFunctionₗ φ]
        rw [hx,
          matrixBilinearForm_apply, ← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        exact dotProduct_comm _ _
      _ = _ := heq.trans (by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := (volume : Measure E)) (p := 2) φ]
          with x hx
        change -(Real.sqrt (reference.coeff j x).det *
          domainRead (c j).coordinateClosure (F.val j) x * ψ x) = f x * W1p.value v x
        rw [show W1p.value v x = ψ x from hx]
        exact neg_mul .. |>.symm)
  intro w
  have hclosed : IsClosed {w : W1p volume Ω 2 | A w = B w} :=
    isClosed_eq (ContinuousLinearMap.continuous A) B.continuous
  have heq := w1p0Submodule_subset_of_isClosed hclosed htest w.property
  exact (energyFormH1L_apply hCoeff _ _).symm.trans (heq.trans (hB w.val))

#print axioms surfaceDensityPoisson_chart_energyFormH1

end PLaplaceGenus.DirichletHolder
