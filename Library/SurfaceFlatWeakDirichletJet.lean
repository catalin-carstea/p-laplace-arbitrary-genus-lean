import SurfaceFlatGlobalZeroTrace
import SurfaceFlatH2Core
import SurfaceFlatCoefficientExtension
import ShiftedFlatWeakDirichletJet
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

/-- A weak surface Dirichlet solution with smooth local forcing has a C²,α
classical jet near each inner-chart physical boundary point. -/
theorem surfaceDensityPoisson_chart_flatBoundary_dirichletJet_of_zeroTrace
    (hα : 0 < α) (hα₁ : α < 1)
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (htrace : T u = 0)
    (j : ι) (x : M) (hx : x ∈ (c j).innerSource)
    (hxB : x ∈ (𝓡∂ 2).boundary M)
    (hC : ∀ k l, ContDiffOn ℝ 3 (fun q => C.coeff j q k l) (c j).coordinateClosure)
    (hF : ContDiffOn ℝ 2 (fun y => -(Real.sqrt (reference.coeff j y).det *
      domainRead (c j).coordinateClosure (F.val j) y)) (c j).coordinateClosure) :
      let q : E := ((c j).chart x).val
      ∃ r > 0, shiftedFlatHalfBallOpen 0 q r ⊆ (c j).domain ∧
        ∃ J : dirichletGraph (F := ℝ) α (shiftedFlatHalfBallCore 0 q r) (shiftedFlatHalfBallOpen 0 q r)
          {y | (y : E) ∈ ball q r ∧ (y : E) 0 = 0},
        domainRead (shiftedFlatHalfBallCore 0 q r) (⇑J.val.1)
          =ᵐ[volume.restrict (shiftedFlatHalfBallOpen 0 q r)] (W1p.value (u.val j) : E → ℝ) := by
  intro q
  let s : E → ℝ := fun y => -(Real.sqrt (reference.coeff j y).det *
    domainRead (c j).coordinateClosure (F.val j) y)
  have hqB : q 0 = 0 := (surfaceBoundaryPoint_iff_chart_zero (hc j)
    ((c j).mem_innerSource_iff.mp hx).1).1 hxB
  have hqC : q ∈ (c j).coordinateClosure :=
    ⟨x, subset_closure ((c j).innerSource_subset_source hx), rfl⟩
  have hqBall : q ∈ ball (c j).center.val (c j).radius :=
    ball_subset_ball (half_le_self (c j).radius_pos.le) ((c j).mem_innerSource_iff.mp hx).2
  have hC₁ (k l : Fin 2) : ContDiffOn ℝ 1 (fun q => C.coeff j q k l) (c j).coordinateClosure :=
    (hC k l).of_le (by norm_num)
  obtain ⟨H, hH, V, hqV, _, lam, Lam, A, K, w, g, hEll, hLip, hw, hwv, _, hAC, hgs⟩ :=
    surfaceDensityPoisson_chart_flatBoundary_globalWitness_of_zeroTrace_with_readings
      hc horient reference C hcover ρ hρ F u hu htrace j x hx hxB hC₁
  have heH : H = coordinateHalfSpace 0 := by
    ext y
    exact hH y
  subst H
  obtain ⟨V₂, hqV₂, Z₂, hZ₂⟩ := surfaceDensityPoisson_chart_flatBoundary_H2_of_zeroTrace
    hc horient reference C hcover ρ hρ F u hu htrace j x hx hxB hC₁
  obtain ⟨VA, hVA, hqVA, B, hB, hBC⟩ :=
    (c j).exists_contDiffOn_matrix_extension_at_innerBoundary (hc j) x hx hxB hC
  obtain ⟨VF, hVF, hqVF, t, ht, hts⟩ :=
    (c j).exists_contDiffOn_extension_at_innerBoundary (hc j) x hx hxB (show ContDiffOn ℝ 2 s _ from hF)
  let P := VA ∩ (fun y => B y 0 0) ⁻¹' Ioi 0
  have hP : IsOpen P := (hB 0 0).continuousOn.isOpen_inter_preimage hVA isOpen_Ioi
  have hqP : q ∈ P := by
    refine ⟨hqVA, ?_⟩
    change 0 < B q 0 0
    rw [hBC ⟨hqVA, hqC⟩]
    exact (C.posDef j q hqC).diag_pos
  let S := (((V : Set E) ∩ V₂) ∩ ball (c j).center.val (c j).radius) ∩ (P ∩ VF)
  have hS : IsOpen S := ((V.isOpen.inter V₂.isOpen).inter isOpen_ball).inter (hP.inter hVF)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (hS.mem_nhds (show q ∈ S from ⟨⟨⟨hqV, hqV₂⟩, hqBall⟩, hqP, hqVF⟩))
  let Ω : Opens E := ⟨shiftedFlatHalfBallOpen 0 q r, isOpen_shiftedFlatHalfBallOpen 0 q r⟩
  let H := coordinateHalfSpace 0
  have hΩH : Ω ≤ H := fun _ hy => hy.2
  have hΩS : (Ω : Set E) ⊆ S := fun _ hy => hball (ball_subset_closedBall hy.1)
  have hΩc : Ω ≤ (c j).domain := fun y hy => ⟨(hΩS hy).1.2, hy.2⟩
  have hΩV : Ω ≤ (c j).domain ⊓ V := fun y hy => ⟨hΩc hy, (hΩS hy).1.1.1⟩
  have hΩV₂ : Ω ≤ (c j).domain ⊓ V₂ := fun y hy => ⟨hΩc hy, (hΩS hy).1.1.2⟩
  have hΩK : (Ω : Set E) ⊆ (c j).coordinateClosure :=
    fun y hy => (c j).domain_subset_coordinateClosure (hc j) (hΩc hy)
  have hBA : EqOn B A Ω := fun y hy =>
    (hBC ⟨(hΩS hy).2.1.1, hΩK hy⟩).trans (hAC (hΩV hy)).symm
  have hEllB : UniformlyEllipticOn (Ω : Set E) B lam Lam := by
    refine ⟨hEll.pos, hEll.le, fun y hy => ?_⟩
    rw [hBA hy]
    exact hEll.2.2 (hΩH hy)
  have hLipB : LipschitzOnWith K (fun y => matrixBilinearForm (B y)) (Ω : Set E) := by
    intro y hy z hz
    simpa only [hBA hy, hBA hz] using hLip y z
  let us : W1p volume Ω 2 := W1p.restrictL hΩH w.val
  have hus := W1p.value_restrictL_ae hΩH w.val
  have hseries : (W1p.value us : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      (W1p.value (u.val j) : E → ℝ) :=
    hus.trans (ae_restrict_of_ae_restrict_of_subset hΩV hwv)
  let Z := Wkp.restrictL hΩV₂ 2 Z₂
  have hZ₂' : Wkp.value 2 Z₂ =
      W1p.value (W1p.restrictL (inf_le_left : (c j).domain ⊓ V₂ ≤ (c j).domain) (u.val j)) := by
    rw [← Wkp.value_firstOrder, Wkp.firstOrder_one, hZ₂]
  have hZ : Wkp.value 2 Z = W1p.value us := by
    apply Lp.ext
    have hZ₀ : (Wkp.value 2 Z : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (Wkp.value 2 Z₂ : E → ℝ) :=
      Wkp.value_restrictL_ae hΩV₂ 2 Z₂
    have hZ₁ : (Wkp.value 2 Z₂ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
        (W1p.value (u.val j) : E → ℝ) := by
      rw [hZ₂']
      exact ae_restrict_of_ae_restrict_of_subset hΩV₂ (W1p.value_restrictL_ae inf_le_left (u.val j))
    exact hZ₀.trans (hZ₁.trans hseries.symm)
  obtain ⟨Ft, hFt⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2) 2
    hVF ht (isCompact_closedBall q r) (fun _ hy => ball_subset_closedBall hy.1)
    (fun y hy => (hball hy).2.2)
  have hgF : (g : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (Wkp.value 2 Ft : E → ℝ) := by
    have hgs' : (g : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] s :=
      ae_restrict_of_ae_restrict_of_subset hΩV hgs
    filter_upwards [hgs', hFt, ae_restrict_mem Ω.isOpen.measurableSet] with y hy₁ hy₂ hy
    rw [hy₁, hy₂, hts ⟨(hΩS hy).2.2, hΩK hy⟩]
  have hBA' : B =ᵐ[volume.restrict (Ω : Set E)] A :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hy => hBA hy
  have hlocal : ∀ v : W1p0 volume Ω 2, energyFormH1 B 0 0 us v.val =
      ∫ y in Ω, Wkp.value 2 Ft y * W1p.value v.val y := by
    intro v
    rw [energyFormH1_congr_ae hBA' EventuallyEq.rfl EventuallyEq.rfl, show us = W1p.restrictL hΩH w.val from rfl,
      energyFormH1_restrictL_eq_setIntegral hΩH ((isWeakSolutionDirichlet_iff g w).1 hw)]
    exact integral_congr_ae (hgF.mono fun y hy => congrArg (· * W1p.value v.val y) hy)
  have hΩcl : closure (Ω : Set E) ⊆ closedBall q r :=
    (closure_mono (show (Ω : Set E) ⊆ ball q r from inter_subset_left)).trans closure_ball_subset_closedBall
  have hΩP : closure (Ω : Set E) ⊆ P := hΩcl.trans fun _ hy => (hball hy).2.1
  have htest := (planar_weak_equation_testFunction_iff
    ((isCompact_closedBall q r).of_isClosed_subset isClosed_closure hΩcl)
    (fun i l => (hB i l).continuousOn.mono (hΩP.trans inter_subset_left)) us (Wkp.value 2 Ft)).2 hlocal
  obtain ⟨J, hJ⟩ := exists_shiftedFlatHalfBall_dirichletJet_of_weak_H2 hα hα₁ 1 0 (by decide)
    q hqB hr hP (fun _ hy => (hball hy).2.1) hEllB hLipB hEll hLip.lipschitzOnWith
    (fun i l => (hB i l).mono inter_subset_left) (fun y hy => ne_of_gt hy.2)
    hw hus.symm Z Ft hZ htest
  have hsmall : shiftedFlatHalfBallOpen 0 q (r / 4) ⊆ (Ω : Set E) := fun y hy =>
    ⟨ball_subset_ball (by linarith : r / 4 ≤ r) hy.1, hy.2⟩
  refine ⟨r / 4, by positivity, hsmall.trans hΩc, J, ?_⟩
  exact hJ.trans (ae_restrict_of_ae_restrict_of_subset hsmall hseries)

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceDensityPoisson_chart_flatBoundary_dirichletJet_of_zeroTrace
