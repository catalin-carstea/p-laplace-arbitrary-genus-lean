import SurfacePoissonChartH1
import CompactMatrixEllipticity
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Function MeasureTheory TopologicalSpace Matrix TauCeti TauCeti.PDE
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

/-- For smooth principal coefficients and forcing, the weak solution has
a smooth representative on the open chart. The sign and reference area
of the planar forcing are those of the surface equation. -/
theorem surfaceDensityPoisson_chart_exists_smooth
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (j : ι)
    (hC : ∀ k l, ContDiffOn ℝ ∞ (fun q => C.coeff j q k l) (c j).domain)
    (hF : ContDiffOn ℝ ∞ (fun q => -(Real.sqrt (reference.coeff j q).det *
      domainRead (c j).coordinateClosure (F.val j) q)) (c j).domain) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (c j).domain ∧
      (W1p.value (u.val j) : E → ℝ) =ᵐ[volume.restrict (c j).domain] g := by
  let Ω := (c j).domain
  let f (q : E) := -(Real.sqrt (reference.coeff j q).det *
    domainRead (c j).coordinateClosure (F.val j) q)
  obtain ⟨lam, Lam, hEll⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (c j).isCompact_coordinateClosure (C.continuousOn j) (C.posDef j)
  have hLocal : ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧
      ∀ k, ∃ v : Wkp volume V 2 k,
        (Wkp.value k v : E → ℝ) =ᵐ[volume.restrict (V : Set E)] f := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
    let V : Opens E := ⟨ball x r, isOpen_ball⟩
    refine ⟨V, mem_ball_self hr, fun k => ?_⟩
    exact Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := V) (p := 2)
      k Ω.isOpen (hF.of_le (by simp)) (isCompact_closedBall x r) ball_subset_closedBall hball
  exact (hEll.mono_set ((c j).domain_subset_coordinateClosure (hc j))).exists_contDiffOn_ae_eq_of_contDiffOn
    (Omega := Ω) (u := u.val j) hC contDiffOn_const contDiffOn_const (f := f) hLocal
    (surfaceDensityPoisson_chart_energyFormH1 hc horient reference C hcover ρ hρ F u hu j)

#print axioms surfaceDensityPoisson_chart_exists_smooth

end PLaplaceGenus.DirichletHolder
