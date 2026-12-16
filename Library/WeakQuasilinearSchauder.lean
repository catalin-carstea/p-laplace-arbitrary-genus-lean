import WeakGradientSchauderC2
import WeakGradientLinearizedLaw
import HolderCompactComposition

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev M := E →L[ℝ] E
private abbrev matrix := Matrix (Fin 2) (Fin 2) ℝ
local instance quasilinearBilinearNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance quasilinearBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local notation "Vol" => (volume : Measure E)

private def coefficientMatrix : M →L[ℝ] matrix :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap

private theorem matrixAct_coefficientMatrix (T : M) :
    (Matrix.toEuclideanLin (coefficientMatrix T)).toContinuousLinearMap = T :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).apply_symm_apply T

private theorem matrixQuadratic_coefficientMatrix (T : M) (v : E) :
    (coefficientMatrix T).toQuadraticForm' v = ⟪v, T v⟫_ℝ := by
  rw [← PDE.matrixBilinearForm_self, PDE.matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM]
  exact congrArg (fun L : M => ⟪v, L v⟫_ℝ) (matrixAct_coefficientMatrix T)

private theorem memLp_two_of_continuousOn_compact
    {F : Type*} [NormedAddCommGroup F] {K : Set E}
    {Ω : Opens E} (hK : IsCompact K) (hΩ : (Ω : Set E) ⊆ K)
    {f : E → F} (hf : ContinuousOn f K) :
    MemLp f 2 ((Vol).restrict (Ω : Set E)) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  let _ : IsFiniteMeasure ((Vol).restrict (Ω : Set E)) := isFiniteMeasure_restrict.2
    ((measure_mono hΩ).trans_lt hK.measure_lt_top).ne
  exact MemLp.of_bound ((hf.mono hΩ).aestronglyMeasurable Ω.isOpen.measurableSet) C
    ((ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet).mono fun x hx => hC x (hΩ hx))

private theorem memLp_two_clm_apply_of_continuousOn_compact
    {K : Set E} {Ω : Opens E} (hK : IsCompact K) (hΩ : (Ω : Set E) ⊆ K)
    {a : E → M} (ha : ContinuousOn a K) {f : E → E}
    (hf : MemLp f 2 ((Vol).restrict (Ω : Set E))) :
    MemLp (fun x => a x (f x)) 2 ((Vol).restrict (Ω : Set E)) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  refine (hf.norm.const_mul C).of_le ?_ ?_
  · exact (ContinuousLinearMap.apply ℝ E).continuous₂.comp_aestronglyMeasurable₂ hf.aestronglyMeasurable
      ((ha.mono hΩ).aestronglyMeasurable Ω.isOpen.measurableSet)
  · filter_upwards [ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet] with x hx
    exact ((a x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hC x (hΩ hx)) (norm_nonneg _)).trans (le_abs_self _))

set_option maxHeartbeats 7200000 in
/-- Interior C² for an actual scalar weak quasilinear flux with a Hölder
gradient and an L² weak Hessian. The principal coefficient is the partial
gradient derivative of the supplied constitutive law. -/
theorem contDiffOn_two_and_holder_gradientDerivative_of_weak_quasilinear_flux
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {W Ω V : Opens E} {K : Set E} (hK : IsCompact K)
    (hΩK : (Ω : Set E) ⊆ K) (hKW : K ⊆ W) (hV : V ≤ Ω)
    {R : ℝ} (hR : 0 < R) (hRV : thickening R (V : Set E) ⊆ Ω)
    {α k : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → X} (hA : ContDiffOn ℝ 1 A W)
    {kDA : ℝ≥0} (hkDA : HolderOnWith kDA α (fderiv ℝ A) K)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (haH : HolderOnWith k α (∇ u) K)
    {D : E → M} (hD : HasWeakFDerivOn Vol Ω (∇ u) D)
    (hDLp : MemLp D 2 ((Vol).restrict (Ω : Set E)))
    {G : X × E → E} {S : Set (X × E)} (hS : IsOpen S)
    (hG : ContDiffOn ℝ 2 G S) (hAS : MapsTo (fun x => (A x, ∇ u x)) K S)
    (hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (fun z => G (A x,z)) (∇ u x) v⟫_ℝ)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E),
      fderiv ℝ (φ : E → ℝ) x (G (A x, ∇ u x)) = 0) :
    ContDiffOn ℝ 2 u V ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (∇ u)) V := by
  let ν := (Vol).restrict (Ω : Set E)
  let a := ∇ u
  let Z := fun x => (A x, a x)
  let C := Z '' K
  let F := fun x => fderiv ℝ G (Z x)
  let DA := fderiv ℝ A
  let DZ := fun x => (DA x).prod (D x)
  let principal := fun x => fderiv ℝ (fun z => G (A x,z)) (a x)
  let b := fun (i : Fin 2) x => fderiv ℝ (fun B => G (B,a x)) (A x) (DA x (e i))
  let P := fun x => coefficientMatrix (principal x)
  have hΩW : Ω ≤ W := hΩK.trans hKW
  have haC : ContinuousOn a W :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen W.isOpen le_rfl)
  have hZc : ContinuousOn Z K := (hA.continuousOn.mono hKW).prodMk (haC.mono hKW)
  have hC : IsCompact C := hK.image_of_continuousOn hZc
  have hCS : C ⊆ S := by rintro z ⟨x, hx, rfl⟩; exact hAS hx
  have hDAc : ContinuousOn DA W := hA.continuousOn_fderiv_of_isOpen W.isOpen le_rfl
  obtain ⟨kA, hkA⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hK W.isOpen hKW
    hA
  have hZH := holderOnWith_prodMk_of_sameExponent hkA haH
  have hFs : ContDiffOn ℝ 1 (fderiv ℝ G) S := hG.fderiv_of_isOpen hS (by norm_num)
  obtain ⟨kF, hkF⟩ := exists_holderOnWith_comp_contDiffOn_compact hC hS hCS
    hZH (show MapsTo Z K C from fun x hx => ⟨x, hx, rfl⟩) hFs
  have hFc : ContinuousOn F K := hkF.continuousOn hα
  have hpart (x : E) (hx : x ∈ K) :
      principal x = (F x).comp (ContinuousLinearMap.inr ℝ X E) := by
    have hD := (hG.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds (hAS hx))
    have hi : HasFDerivAt (fun z => (A x,z)) (ContinuousLinearMap.inr ℝ X E) (a x) := by
      convert (hasFDerivAt_const (A x) (a x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (a x)) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro z
        simp
    exact (hD.hasFDerivAt.comp (a x) hi).fderiv
  have hpartB (i : Fin 2) (x : E) (hx : x ∈ K) :
      b i x = F x (DA x (e i), 0) := by
    have hD := (hG.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds (hAS hx))
    have hi : HasFDerivAt (fun B => (B,a x)) (ContinuousLinearMap.inl ℝ X E) (A x) := by
      convert (hasFDerivAt_id (𝕜 := ℝ) (A x)).prodMk (hasFDerivAt_const (a x) (A x)) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro z
        simp
    exact congrArg (fun T : X →L[ℝ] E => T (DA x (e i))) (hD.hasFDerivAt.comp (A x) hi).fderiv
  let L := (ContinuousLinearMap.compL ℝ E (X × E) E).flip (ContinuousLinearMap.inr ℝ X E)
  let readP := PDE.matrixBilinearFormLinear.comp (coefficientMatrix.comp L)
  obtain ⟨kP, hkP⟩ := exists_holderOnWith_comp_contDiffOn_compact
    (hK.image_of_continuousOn hFc) isOpen_univ (subset_univ _)
    hkF (show MapsTo F K (F '' K) from fun x hx => ⟨x, hx, rfl⟩) readP.contDiff.contDiffOn
  have hPH : HolderOnWith kP α (fun x => PDE.matrixBilinearForm (P x)) K :=
    holderOnWith_congr_eqOn hkP fun x hx => by
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        PDE.matrixBilinearFormLinear_apply, readP, P, hpart x hx]
      rfl
  have hpc : ContinuousOn principal K := (L.continuous.comp_continuousOn hFc).congr
    fun x hx => hpart x hx
  have hb (i : Fin 2) : ∃ kB : ℝ≥0, HolderOnWith kB α (fun x => -b i x) K := by
    let pair := fun x => (F x, DA x)
    let O := ((X × E) →L[ℝ] E) × (E →L[ℝ] X)
    let readout : O → E := fun w => -w.1 (w.2 (e i), 0)
    have hReadout : ContDiff ℝ 1 readout := by
      exact (contDiff_fst.clm_apply
        (((ContinuousLinearMap.apply ℝ X (e i)).contDiff.comp contDiff_snd).prodMk contDiff_const)).neg
    have hpair := holderOnWith_prodMk_of_sameExponent hkF hkDA
    obtain ⟨kB, hkB⟩ := exists_holderOnWith_comp_contDiffOn_compact
      (hK.image_of_continuousOn (hpair.continuousOn hα)) isOpen_univ (subset_univ _)
      hpair (show MapsTo pair K (pair '' K) from fun x hx => ⟨x, hx, rfl⟩) hReadout.contDiffOn
    exact ⟨kB, holderOnWith_congr_eqOn hkB fun x hx => congrArg Neg.neg (hpartB i x hx)⟩
  choose kB hkB using hb
  obtain ⟨c, hc, hlower⟩ := hcoercive
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hpc
  have hell : PDE.UniformlyEllipticOn (V : Set E) P c (max c N) := by
    refine ⟨hc, le_max_left _ _, fun x hx => ⟨fun v => ?_, fun v w => ?_⟩⟩
    · exact (hlower x (hΩK (hV hx)) v).trans_eq (matrixQuadratic_coefficientMatrix _ _).symm
    · rw [← Matrix.inner_toEuclideanCLM]
      change |⟪v, (Matrix.toEuclideanLin (P x)).toContinuousLinearMap w⟫_ℝ| ≤ _
      rw [matrixAct_coefficientMatrix]
      calc
        _ ≤ ‖v‖ * ‖principal x w‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (max c N * ‖w‖) := mul_le_mul_of_nonneg_left
          (((principal x).le_opNorm w).trans (mul_le_mul_of_nonneg_right
            ((hN x (hΩK (hV hx))).trans (le_max_right _ _)) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
  have hDA₂ := memLp_two_of_continuousOn_compact hK hΩK (hDAc.mono hKW)
  let ProdL := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := X) (G := E) ℝ
  have hDZ₂ : MemLp DZ 2 ν := by
    refine (hDA₂.norm.add hDLp.norm).of_le
      (ProdL.continuous.comp_aestronglyMeasurable (hDA₂.aestronglyMeasurable.prodMk hDLp.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    change ‖ProdL (DA x, D x)‖ ≤ ‖‖DA x‖ + ‖D x‖‖
    rw [ProdL.norm_map, Prod.norm_def, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hΩae := ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet
  have hJ := (hasWeakFDerivOn_comp_of_contDiffOn_compact_range
    (hA.mono hΩW |>.hasWeakFDerivOn_fderiv |>.prodMk hD)
    ((hZc.mono hΩK).aestronglyMeasurable Ω.isOpen.measurableSet) hDZ₂ hC hS hCS
    (hΩae.mono fun x hx => ⟨x, hΩK hx, rfl⟩) (hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).1
  have huD : HasWeakFDerivOn Vol Ω u (fun x => innerSL ℝ (a x)) := by
    exact (hu.mono hΩW).hasWeakFDerivOn_fderiv.congr_ae_deriv
      (Eventually.of_forall fun x => (toDual_gradient (f := u) (x := x)).symm)
  refine contDiffOn_two_and_holder_gradientDerivative_of_weak_gradient_linearized_holder hV hR hRV hα hα₁ hell
    (hPH.mono (hRV.trans hΩK)) (fun i => (hkB i).mono (hRV.trans hΩK))
    (hu.mono hΩW) hD (memLp_two_of_continuousOn_compact hK hΩK (haC.mono hKW)) hDLp
    (fun i => memLp_two_of_continuousOn_compact hK hΩK ((hkB i).continuousOn hα)) ?_ ?_
  · intro i
    simpa only [P, matrixAct_coefficientMatrix, Function.comp_apply, ContinuousLinearMap.apply_apply] using
      memLp_two_clm_apply_of_continuousOn_compact hK hΩK hpc
        ((ContinuousLinearMap.apply ℝ E (e i)).comp_memLp' hDLp)
  · intro i φ
    have hDiff : ∀ᵐ x ∂ν, DifferentiableAt ℝ G (A x,a x) :=
      hΩae.mono fun x hx => (hG.differentiableOn (by norm_num)).differentiableAt
        (hS.mem_nhds (hAS (hΩK hx)))
    simpa only [P, matrixAct_coefficientMatrix, sub_neg_eq_add, add_comm] using
      (weak_gradientComponent_linearized_flux_law huD hD hDiff hJ hweak e (e i)).2 φ

theorem contDiffOn_two_of_weak_quasilinear_flux
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {W Ω V : Opens E} {K : Set E} (hK : IsCompact K)
    (hΩK : (Ω : Set E) ⊆ K) (hKW : K ⊆ W) (hV : V ≤ Ω)
    {R : ℝ} (hR : 0 < R) (hRV : thickening R (V : Set E) ⊆ Ω)
    {α k : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → X} (hA : ContDiffOn ℝ 2 A W)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (haH : HolderOnWith k α (∇ u) K)
    {D : E → M} (hD : HasWeakFDerivOn Vol Ω (∇ u) D)
    (hDLp : MemLp D 2 ((Vol).restrict (Ω : Set E)))
    {G : X × E → E} {S : Set (X × E)} (hS : IsOpen S)
    (hG : ContDiffOn ℝ 2 G S) (hAS : MapsTo (fun x => (A x, ∇ u x)) K S)
    (hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (fun z => G (A x,z)) (∇ u x) v⟫_ℝ)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E),
      fderiv ℝ (φ : E → ℝ) x (G (A x, ∇ u x)) = 0) :
    ContDiffOn ℝ 2 u V := by
  obtain ⟨_, hkDA⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hK W.isOpen hKW
    (hA.fderiv_of_isOpen W.isOpen (by norm_num) : ContDiffOn ℝ 1 (fderiv ℝ A) W)
  exact (contDiffOn_two_and_holder_gradientDerivative_of_weak_quasilinear_flux
    hK hΩK hKW hV hR hRV hα hα₁ (hA.of_le (by norm_num)) hkDA hu haH hD hDLp
    hS hG hAS hcoercive hweak).1

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_two_and_holder_gradientDerivative_of_weak_quasilinear_flux
