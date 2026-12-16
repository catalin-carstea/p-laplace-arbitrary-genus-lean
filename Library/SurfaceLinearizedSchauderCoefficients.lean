import SurfaceLinearizedCoefficientReadings
import CompactMatrixEllipticity
import EllipticCoefficientFreeze

noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

open Filter Function Set Matrix TauCeti TauCeti.PDE
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ) (hα : α ≤ 1)

local notation "J" => SurfaceJets α c

include coeff hα in
/-- The exact principal and first-order coefficients of the normalized surface linearization
meet the ellipticity, boundedness, and Hölder hypotheses of the local Schauder estimates. -/
theorem exists_surfaceJetLinearized_schauderCoefficients
    {p : ℝ} (hp : 1 < p) (hσ : ∀ x, 0 < σ x) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (i : ι) :
    ∃ (a : E → Mat₂) (b : E → E) (lam Lam : ℝ) (Ka KB MB : ℝ≥0),
      UniformlyEllipticOn (c i).coordinateClosure a lam Lam ∧
      (∀ x ∈ (c i).coordinateClosure, (a x).IsHermitian) ∧
      (∀ k l, HolderOnWith Ka α (fun x => a x k l) (c i).coordinateClosure) ∧
      HolderOnWith KB α b (c i).coordinateClosure ∧
      (∀ x ∈ (c i).coordinateClosure, ‖b x‖ ≤ MB) ∧
      ∀ (w : J) x, x ∈ (c i).domain →
        normalizedChartResidual c reference
          (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc) i x =
          contractEllipticJet (a x) (surfaceJetSecond c w i x) + surfaceJetFirst c w i x (b x) := by
  obtain ⟨A, B, hA, hEq⟩ := exists_surfaceJetLinearized_coefficientReadings c hc horient coeff hα p z₀ hnc i
  let S := (c i).coordinateClosure
  let read (F : HolderSpace α S ℝ) := domainRead S F
  let a (x : E) : Mat₂ := Matrix.of (fun k l => read (A k l) x)
  let b (x : E) : E := ∑ l, read (B l) x • e l
  let Ka : ℝ≥0 := ∑ k, ∑ l, ‖A k l‖₊
  let KB : ℝ≥0 := ∑ l, ‖B l‖₊
  let MB : ℝ≥0 := ∑ l, ‖(B l).toBoundedContinuousFunction‖₊
  have haRead (x : E) (hx : x ∈ S) : a x = Matrix.of (fun k l => A k l ⟨x, hx⟩) := by
    ext k l
    exact domainRead_of_mem _ _ hx
  have haPos (x : E) (hx : x ∈ S) : (a x).PosDef := by
    rw [haRead x hx, hA]
    exact (linearizedChartDensity_posDef hp g hσ
      (surfaceJetNoncriticalCovectors c hc horient z₀ hnc) i x hx).smul
      (inv_pos.mpr (Real.sqrt_pos.2 (reference.posDef i x hx).det_pos))
  have haContinuous : ContinuousOn a S := by
    apply continuousOn_pi.mpr
    intro k
    apply continuousOn_pi.mpr
    intro l
    exact continuousOn_domainRead _ _
  obtain ⟨lam, Lam, hEll⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (c i).isCompact_coordinateClosure haContinuous haPos
  have hAh (k l : Fin 2) : HolderOnWith Ka α (fun x => a x k l) S := by
    have hf : HolderOnWith ‖A k l‖₊ α (fun x => a x k l) S := by
      apply HolderOnWith.of_dist_le
      intro x hx y hy
      rw [haRead x hx, haRead y hy]
      exact (A k l).holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    have hk : ‖A k l‖₊ ≤ ∑ j, ‖A k j‖₊ :=
      Finset.single_le_sum (f := fun j => ‖A k j‖₊) (fun _ _ => by positivity) (Finset.mem_univ l)
    have hl : (∑ j, ‖A k j‖₊) ≤ Ka :=
      Finset.single_le_sum (f := fun n => ∑ j, ‖A n j‖₊) (fun _ _ => by positivity) (Finset.mem_univ k)
    exact hf.mono_const (hk.trans hl)
  have hbh : HolderOnWith KB α b S := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [dist_eq_norm]
    change ‖(∑ l, read (B l) x • e l) - (∑ l, read (B l) y • e l)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs]
    rw [NNReal.coe_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    unfold read
    rw [domainRead_of_mem _ _ hx, domainRead_of_mem _ _ hy]
    have hf := (B l).holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    change dist (B l ⟨x, hx⟩) (B l ⟨y, hy⟩) ≤ ‖B l‖ * dist x y ^ (α : ℝ) at hf
    rw [Real.dist_eq] at hf
    exact hf
  have hbBd (x : E) (hx : x ∈ S) : ‖b x‖ ≤ MB := by
    unfold b
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, OrthonormalBasis.norm_eq_one, mul_one]
    dsimp only [MB]
    rw [NNReal.coe_sum]
    apply Finset.sum_le_sum
    intro l _
    unfold read
    rw [domainRead_of_mem _ _ hx]
    exact (B l).toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hx⟩
  refine ⟨a, b, lam, Lam, Ka, KB, MB, hEll, fun x hx => (haPos x hx).isHermitian, hAh, hbh, hbBd, ?_⟩
  intro w x hx
  have hx' := (c i).domain_subset_coordinateClosure (hc i) hx
  rw [hEq w ⟨x, hx'⟩ hx, haRead x hx']
  simp only [contractEllipticJet, b, map_sum, map_smul, Matrix.of_apply, surfaceJetCovector,
    EuclideanSpace.basisFun_apply, smul_eq_mul, read]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [domainRead_of_mem _ _ hx']

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceJetLinearized_schauderCoefficients
