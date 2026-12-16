import SurfaceFlatWeakDirichletJet
import SurfaceBoundaryIsothermalChart
import PlanarFlatBoundarySmooth
import CompactMatrixEllipticity

/-!
# Smoothness up to the flat face of a zero-trace surface Poisson solution

For smooth density coefficients and smooth forcing readings on the closed chart
cores, a weak zero-trace solution of the surface Poisson problem agrees, on a
flat half ball around each inner-chart physical boundary point, with a function
smooth on the open half ball whose iterated derivatives all extend continuously
to the closed half ball.  The coefficient and the forcing are extended across
the face (Seeley), the coefficient is symmetrized and restricted to where it is
positive definite, and `planar_flatHalfBall_contDiff_up_to_boundary_forcing` is
applied to the global zero-trace witness.
-/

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

/-- **Smoothness up to the flat face.** A weak zero-trace surface Poisson
solution with smooth coefficient and forcing readings agrees, on a flat half
ball around an inner-chart physical boundary point, with a smooth function all
of whose iterated derivatives extend continuously to the closed half ball. -/
theorem surfaceDensityPoisson_chart_flatBoundary_smooth_of_zeroTrace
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
    (hC : ∀ k l, ContDiffOn ℝ ∞ (fun q => C.coeff j q k l) (c j).coordinateClosure)
    (hF : ContDiffOn ℝ ∞ (fun y => -(Real.sqrt (reference.coeff j y).det *
      domainRead (c j).coordinateClosure (F.val j) y)) (c j).coordinateClosure) :
    let q : E := ((c j).chart x).val
    ∃ s > 0, shiftedFlatHalfBallOpen 0 q s ⊆ (c j).domain ∧
      ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (shiftedFlatHalfBallOpen 0 q s) ∧
        (W1p.value (u.val j) : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen 0 q s)] v ∧
        ∀ n : ℕ, ∃ G : E → E [×n]→L[ℝ] ℝ, ContinuousOn G (shiftedFlatHalfBallCore 0 q s) ∧
          EqOn (iteratedFDeriv ℝ n v) G (shiftedFlatHalfBallOpen 0 q s) := by
  intro q
  have hqB : q 0 = 0 := (surfaceBoundaryPoint_iff_chart_zero (hc j)
    ((c j).mem_innerSource_iff.mp hx).1).1 hxB
  have hqC : q ∈ (c j).coordinateClosure :=
    ⟨x, subset_closure ((c j).innerSource_subset_source hx), rfl⟩
  have hqBall : q ∈ ball (c j).center.val (c j).radius :=
    ball_subset_ball (half_le_self (c j).radius_pos.le) ((c j).mem_innerSource_iff.mp hx).2
  have hC₁ (k l : Fin 2) : ContDiffOn ℝ 1 (fun q => C.coeff j q k l) (c j).coordinateClosure :=
    (hC k l).of_le (by simp)
  obtain ⟨H, hH, V, hqV, _, lam, Lam, A, K, w, g, hEll, hLip, hw, hwv, _, hAC, hgs⟩ :=
    surfaceDensityPoisson_chart_flatBoundary_globalWitness_of_zeroTrace_with_readings
      hc horient reference C hcover ρ hρ F u hu htrace j x hx hxB hC₁
  have heH : H = coordinateHalfSpace 0 := by
    ext y
    exact hH y
  subst H
  obtain ⟨VA, hVA, hqVA, B, hB, hBC⟩ :=
    (c j).exists_contDiffOn_matrix_extension_at_innerBoundary_smooth (hc j) x hx hxB hC
  obtain ⟨VF, hVF, hqVF, t, ht, hts⟩ :=
    (c j).exists_contDiffOn_extension_at_innerBoundary_smooth (hc j) x hx hxB hF
  -- symmetrize the extension
  have hCsymm : ∀ y ∈ (c j).coordinateClosure, (C.coeff j y)ᵀ = C.coeff j y := fun y hy => by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (C.posDef j y hy).isHermitian
  let S : E → Mat₂ := fun y => (1 / 2 : ℝ) • (B y + (B y)ᵀ)
  have hS : ∀ i l, ContDiffOn ℝ ∞ (fun y => S y i l) VA := by
    intro i l
    simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    exact contDiffOn_const.mul ((hB i l).add (hB l i))
  have hSC : EqOn S (C.coeff j) (VA ∩ (c j).coordinateClosure) := fun y hy => by
    simp only [S, hBC hy, hCsymm y hy.2]
    ext i l
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hSsymm : ∀ y, (S y).IsHermitian := fun y => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i l
    simp only [S, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hdetS : ContDiffOn ℝ ∞ (fun y => (S y).det) VA := by
    simp only [Matrix.det_fin_two]
    exact ((hS 0 0).mul (hS 1 1)).sub ((hS 0 1).mul (hS 1 0))
  let P := VA ∩ (fun y => (S y 0 0, (S y).det)) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
  have hP : IsOpen P :=
    ((hS 0 0).continuousOn.prodMk hdetS.continuousOn).isOpen_inter_preimage hVA
      (isOpen_Ioi.prod isOpen_Ioi)
  have hSpos : ∀ y ∈ P, (S y).PosDef := fun y hy =>
    posDef_of_mat₂ (hSsymm y) hy.2.1 hy.2.2
  have hqP : q ∈ P := by
    refine ⟨hqVA, ?_⟩
    change 0 < S q 0 0 ∧ 0 < (S q).det
    rw [hSC ⟨hqVA, hqC⟩]
    exact ⟨(C.posDef j q hqC).diag_pos, (C.posDef j q hqC).det_pos⟩
  -- a closed ball on which everything is defined
  let O := ((V : Set E) ∩ ball (c j).center.val (c j).radius) ∩ (P ∩ VF)
  have hO : IsOpen O := (V.isOpen.inter isOpen_ball).inter (hP.inter hVF)
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (hO.mem_nhds (show q ∈ O from ⟨⟨hqV, hqBall⟩, hqP, hqVF⟩))
  have hballVA : closedBall q R ⊆ VA := fun y hy => (hball hy).2.1.1
  obtain ⟨lam', Lam', hEllS⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (isCompact_closedBall q R)
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun l => (hS i l).continuousOn.mono hballVA)
    (fun y hy => hSpos y (hball hy).2.1)
  set r := R / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrR : r < R := by linarith
  let Ω : Opens E := ⟨shiftedFlatHalfBallOpen 0 q r, isOpen_shiftedFlatHalfBallOpen 0 q r⟩
  have hΩH : Ω ≤ coordinateHalfSpace 0 := fun _ hy => hy.2
  have hΩO : (Ω : Set E) ⊆ O := fun y hy =>
    hball (ball_subset_closedBall (ball_subset_ball hrR.le hy.1))
  have hΩc : Ω ≤ (c j).domain := fun y hy => ⟨(hΩO hy).1.2, hy.2⟩
  have hΩV : Ω ≤ (c j).domain ⊓ V := fun y hy => ⟨hΩc hy, (hΩO hy).1.1⟩
  have hΩK : (Ω : Set E) ⊆ (c j).coordinateClosure :=
    fun y hy => (c j).domain_subset_coordinateClosure (hc j) (hΩc hy)
  have hSA : EqOn S A Ω := fun y hy =>
    (hSC ⟨(hΩO hy).2.1.1, hΩK hy⟩).trans (hAC (hΩV hy)).symm
  let us : W1p volume Ω 2 := W1p.restrictL hΩH w.val
  have hus := W1p.value_restrictL_ae hΩH w.val
  have hseries : (W1p.value us : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      (W1p.value (u.val j) : E → ℝ) :=
    hus.trans (ae_restrict_of_ae_restrict_of_subset hΩV hwv)
  have hΩcl : closure (Ω : Set E) ⊆ closedBall q r :=
    (closure_mono (show (Ω : Set E) ⊆ ball q r from inter_subset_left)).trans
      closure_ball_subset_closedBall
  have hrB : closedBall q r ⊆ closedBall q R := closedBall_subset_closedBall hrR.le
  obtain ⟨Ft, hFt⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) 2 hVF (ht.of_le (by simp)) (isCompact_closedBall q r)
    (fun _ hy => ball_subset_closedBall hy.1) (fun y hy => (hball (hrB hy)).2.2)
  have hgF : (g : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (Wkp.value 2 Ft : E → ℝ) := by
    have hgs' : (g : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] _ :=
      ae_restrict_of_ae_restrict_of_subset hΩV hgs
    filter_upwards [hgs', hFt, ae_restrict_mem Ω.isOpen.measurableSet] with y hy₁ hy₂ hy
    rw [hy₁, hy₂, hts ⟨(hΩO hy).2.2, hΩK hy⟩]
  have hSA' : S =ᵐ[volume.restrict (Ω : Set E)] A :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hy => hSA hy
  have hlocal : ∀ v : W1p0 volume Ω 2, energyFormH1 S 0 0 us v.val =
      ∫ y in Ω, Wkp.value 2 Ft y * W1p.value v.val y := by
    intro v
    rw [energyFormH1_congr_ae hSA' EventuallyEq.rfl EventuallyEq.rfl,
      show us = W1p.restrictL hΩH w.val from rfl,
      energyFormH1_restrictL_eq_setIntegral hΩH ((isWeakSolutionDirichlet_iff g w).1 hw)]
    exact integral_congr_ae (hgF.mono fun y hy => congrArg (· * W1p.value v.val y) hy)
  have htest := (planar_weak_equation_testFunction_iff
    ((isCompact_closedBall q r).of_isClosed_subset isClosed_closure hΩcl)
    (fun i l => (hS i l).continuousOn.mono (hΩcl.trans (hrB.trans hballVA))) us
    (Wkp.value 2 Ft)).2 hlocal
  have htest' : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 S 0 0 us (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ y, (φ : E → ℝ) y • t y := by
    intro φ
    rw [htest φ, ← setIntegral_smul_eq_integral_smul (μ := volume) (w := (Wkp.value 2 Ft : E → ℝ)) φ,
      ← setIntegral_smul_eq_integral_smul (μ := volume) (w := t) φ]
    refine integral_congr_ae ?_
    filter_upwards [hFt] with y hy
    rw [hy]
  have hUball : closedBall q r ⊆ ball q R := closedBall_subset_ball hrR
  obtain ⟨v, hv, huv, hext⟩ := planar_flatHalfBall_contDiff_up_to_boundary_forcing 0 q hqB
    isOpen_ball hUball (hEllS.mono_set ball_subset_closedBall)
    (fun i l => (hS i l).mono (ball_subset_closedBall.trans hballVA)) w us hus
    (ht.mono fun y hy => (hball (ball_subset_closedBall hy)).2.2) htest'
    (s := r / 2) (by positivity) (by linarith)
  have hsmall : shiftedFlatHalfBallOpen 0 q (r / 2) ⊆ (Ω : Set E) := fun y hy =>
    ⟨ball_subset_ball (by linarith : r / 2 ≤ r) hy.1, hy.2⟩
  refine ⟨r / 2, by positivity, hsmall.trans hΩc, v, hv, ?_, hext⟩
  exact Filter.EventuallyEq.trans
    (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsmall hseries)) huv

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceDensityPoisson_chart_flatBoundary_smooth_of_zeroTrace
