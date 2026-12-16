import WolffDevelopedCorrectionSolution
import WolffDevelopedPhysicalMetric
import WolffConformalStrongFromTests

noncomputable section

set_option maxHeartbeats 1000000

open Function Matrix MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions Gradient Manifold Matrix Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι ι' : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Pull the same local solution to a planar parametrization of the
carrier, with its original conformal metric and the original weight. -/
theorem DevelopedCorrectionSolution.strong_in_conformal_parametrization
    {p : ℝ} (hp : 1 < p) {κ : M → E} {γ : M → ℝ}
    (sol : DevelopedCorrectionSolution (ι := ι) p κ γ)
    (c : ι' → RelativelyCompactSurfaceChart M) (hc : ∀ j, (c j).chart ∈ atlas H M)
    (hCover : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (hκ : ContMDiff HS IE ∞ κ) (hκI : ∀ x, Injective (mfderiv HS IE κ x))
    (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    (i : ι) {O : Opens E} (r : E → M) (hr : ContMDiffOn IE HS ∞ r O)
    (hR : MapsTo r O ((sol.sheet i).source ∩ (sol.regular : Set M)))
    (G : E → Mat₂) (σ logFactor : E → ℝ)
    (hOrient : ∀ q ∈ O, 0 < (euclideanJacobian (fderiv ℝ (κ ∘ r) q)).det)
    (hG : ∀ q ∈ O, let P₀ := euclideanJacobian (fderiv ℝ (κ ∘ r) q)
      G q = Real.exp (2 * logFactor q) • (P₀ᵀ * P₀))
    (hγRead : ∀ q ∈ O, γ (r q) = σ q * Real.exp ((2-p) * logFactor q)) :
    ∀ q ∈ O, coordinateDivergence
      (fun z => WithLp.toLp 2 (σ z • fluxVector p (G z)
        (WithLp.ofLp (gradient (sol.value ∘ r) z)))) q = 0 := by
  let e := sol.sheet i
  let φ := sol.phase ∘ r
  let u := sol.value ∘ r
  let v := sol.value ∘ e.symm
  let Q := intrinsicAdaptedJacobian κ sol.phase ∘ e.symm
  let P₀ (q : E) := euclideanJacobian (fderiv ℝ (κ ∘ r) q)
  let γ' := γ ∘ e.symm
  let A (z : E) := weightedPChartMatrix p (γ' z) ((Q z)⁻¹ᵀ * (Q z)⁻¹)
  have hInt : e.source ⊆ (HS).interior M := (sol.source_subset i).trans sol.domain_interior
  have ⟨hOpen,hSmooth,hNoncritical⟩ :=
    developingBranch_localSmooth_noncritical c hc hCover sol.phase sol.phase_smooth
      sol.phase_immersive e (sol.sheet_phase i) hInt sol.regular sol.value sol.value_smooth sol.noncritical
  let U : Opens E := ⟨e.target ∩ e.symm ⁻¹' (sol.regular : Set M),hOpen⟩
  let D : Opens E := ⟨e.target,e.open_target⟩
  have hSubset : U ≤ D := inter_subset_left
  have hφ (q : E) (hq : q ∈ O) : φ q = e (r q) := (sol.sheet_phase i (hR hq).1).symm
  have hRead (q : E) (hq : q ∈ O) : e.symm (φ q) = r q :=
    (congrArg e.symm (hφ q hq)).trans (e.left_inv (hR hq).1)
  have hMap : MapsTo φ O U := by
    intro q hq
    refine ⟨(hφ q hq).symm ▸ e.map_source (hR hq).1, ?_⟩
    change e.symm (φ q) ∈ (sol.regular : Set M)
    rw [hRead q hq]
    exact (hR hq).2
  have hu : EqOn u (v ∘ φ) O := fun q hq => (congrArg sol.value (hRead q hq)).symm
  have hφS : ContDiffOn ℝ 2 φ O := (contMDiffOn_iff_contDiffOn.mp
    (sol.phase_smooth.comp_contMDiffOn hr)).of_le (by simp)
  have hJ (q : E) (hq : q ∈ O) :
      let P := euclideanJacobian (fderiv ℝ φ q)
      0 < P.det ∧ P = Q (φ q) * P₀ q := by
    have hM := euclideanJacobian_comp_adapted_mul κ sol.phase hκ sol.phase_smooth hκI r q
      (((hr q hq).contMDiffAt (O.isOpen.mem_nhds hq)).mdifferentiableAt (by simp))
    have hEq : euclideanJacobian (fderiv ℝ φ q) = Q (φ q) * P₀ q := by
      have hQread : Q (φ q) = intrinsicAdaptedJacobian κ sol.phase (r q) :=
        congrArg (intrinsicAdaptedJacobian κ sol.phase) (hRead q hq)
      rw [hQread]
      exact hM
    exact ⟨by rw [hEq,Matrix.det_mul]; exact mul_pos (sol.phase_pos _) (hOrient q hq),hEq⟩
  have hGPos (q : E) (hq : q ∈ O) : (G q).PosDef := by
    rw [hG q hq]
    have hP := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr (hOrient q hq).ne')
    have hGram := Matrix.PosDef.conjTranspose_mul_self (P₀ q)
      (Matrix.mulVec_injective_of_isUnit hP)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hGram.smul (Real.exp_pos (2 * logFactor q))
  have hAS := (developingBranch_physicalMetric c hc hCover κ sol.phase hκ sol.phase_smooth
    hκI sol.phase_immersive γ hγ hγpos sol.phase_pos e (sol.sheet_phase i) hInt p).1
  have hWeak := weightedChartTests_restrict hSubset A v (sol.weak i)
  exact coordinateDivergence_conformal_adapted_of_tests hp φ hφS hMap u v hu
    (hSmooth.of_le (by simp)) hNoncritical P₀ Q G σ γ' logFactor
    (fun q hq => (hOrient q hq).ne') (fun z _ => (sol.phase_pos (e.symm z)).ne')
    hGPos hJ hG (fun q hq => (congrArg γ (hRead q hq)).trans (hγRead q hq)) (fun z _ => hγpos (e.symm z))
    ((hAS.mono hSubset).of_le (by simp)) hWeak

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.DevelopedCorrectionSolution.strong_in_conformal_parametrization
