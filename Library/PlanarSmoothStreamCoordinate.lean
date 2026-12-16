import PlanarWeakStreamEquation
import CompactMatrixEllipticity
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.Smooth

noncomputable section

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter LineDeriv Matrix MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
abbrev planarClassicalCovector (u : E → ℝ) (q : E) : Covector :=
  fun i => fderiv ℝ u q (b i)

/-- A stream relation with a smooth elliptic principal coefficient
upgrades a classical C¹ potential to a smooth potential in the interior. -/
theorem planar_contDiffOn_of_c1_stream {S : Set E} (hS : IsOpen S)
    {a : E → Mat₂} (ha : ∀ i j, ContDiffOn ℝ ∞ (fun q => a q i j) S)
    (haPos : ∀ q ∈ S, (a q).PosDef) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 1 u S) (hv : ContDiffOn ℝ 1 v S)
    (hstream : ∀ q ∈ S, planarClassicalCovector v q =
      streamCovector (a q) (planarClassicalCovector u q)) :
    ContDiffOn ℝ ∞ u S := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨r, hr, hR⟩ := nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hx)
  let Ω : Opens E := ⟨ball x r, isOpen_ball⟩
  have hΩ : (Ω : Set E) ⊆ S := ball_subset_closedBall.trans hR
  have hK := isCompact_closedBall x r
  have hcl : closure (Ω : Set E) ⊆ closedBall x r := closure_ball_subset_closedBall
  have hclK : IsCompact (closure (Ω : Set E)) := hK.of_isClosed_subset isClosed_closure hcl
  obtain ⟨U, hU, hU'⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) hS hu hK ball_subset_closedBall hR
  obtain ⟨V, _, hV'⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) hS hv hK ball_subset_closedBall hR
  have hs : ∀ᵐ q ∂volume.restrict Ω,
      planarWeakCovector V q = streamCovector (a q) (planarWeakCovector U q) := by
    filter_upwards [hU', hV', ae_restrict_mem (μ := (volume : Measure E)) Ω.isOpen.measurableSet]
      with q hqU hqV hq
    have hqU' : planarWeakCovector U q = planarClassicalCovector u q := by
      funext i
      simp only [planarWeakCovector, hqU, innerSL_apply_apply, inner_gradient_left]
    have hqV' : planarWeakCovector V q = planarClassicalCovector v q := by
      funext i
      simp only [planarWeakCovector, hqV, innerSL_apply_apply, inner_gradient_left]
    rw [hqU', hqV', hstream q (hΩ hq)]
  have haCont : ∀ i j, ContinuousOn (fun q => a q i j) (closure (Ω : Set E)) :=
    fun i j => (ha i j).continuousOn.mono (hcl.trans hR)
  have hWeak (w : W1p0 volume Ω 2) : energyFormH1 a 0 0 U w.val = 0 := by
    have hTest (φ : 𝓓(Ω, ℝ)) : energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ q, (φ : E → ℝ) q • (0 : Lp ℝ 2 (volume.restrict Ω)) q := by
      rw [planar_energyFormH1_zero_of_weak_stream
        (fun i j => (ha i j).continuousOn.mono hΩ) U V hs φ,
        ← setIntegral_smul_eq_integral_smul φ]
      symm
      calc
        (∫ q in Ω, (φ : E → ℝ) q • (0 : Lp ℝ 2 (volume.restrict Ω)) q) =
            ∫ q in (Ω : Set E), (0 : ℝ) := by
          refine integral_congr_ae ((Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))).mono
            fun q hq => ?_)
          simp only [smul_eq_mul, mul_eq_zero]
          exact Or.inr hq
        _ = 0 := integral_zero _ _
    have h := (planar_weak_equation_testFunction_iff hclK haCont U 0).mp hTest w
    refine h.trans ?_
    calc
      (∫ q in Ω, (0 : Lp ℝ 2 (volume.restrict Ω)) q * W1p.value w.val q) =
          ∫ q in (Ω : Set E), (0 : ℝ) := by
        refine integral_congr_ae ((Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))).mono
          fun q hq => ?_)
        simp only [mul_eq_zero]
        exact Or.inl hq
      _ = 0 := integral_zero _ _
  have hac : ContinuousOn a (closedBall x r) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (ha i j).continuousOn.mono hR
  obtain ⟨lam, Lam, hEll⟩ :=
    exists_uniformlyEllipticOn_of_compact_posDef hK hac fun q hq => haPos q (hR hq)
  have hZero : ∀ q ∈ Ω, ∃ W : Opens E, q ∈ W ∧ ∀ k, ∃ F : Wkp volume W 2 k,
      (Wkp.value k F : E → ℝ) =ᵐ[volume.restrict (W : Set E)] 0 := by
    intro q hq
    refine ⟨Ω, hq, fun k => ⟨0, ?_⟩⟩
    rw [← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _
  have hEllΩ := hEll.mono_set (ball_subset_closedBall : ball x r ⊆ closedBall x r)
  obtain ⟨g, hg, hUg⟩ := hEllΩ.exists_contDiffOn_ae_eq_of_contDiffOn
    (Omega := Ω) (fun i j => (ha i j).mono hΩ)
      contDiffOn_const contDiffOn_const (f := 0) hZero (fun w => by
        simp only [Pi.zero_apply, zero_mul, MeasureTheory.integral_zero]; exact hWeak w)
  have hEq : EqOn u g Ω := Measure.eqOn_open_of_ae_eq (hU.symm.trans hUg) Ω.isOpen
    (hu.continuousOn.mono hΩ) hg.continuousOn
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, (hg.congr hEq).mono inter_subset_right⟩

#print axioms planar_contDiffOn_of_c1_stream

end PLaplaceGenus
