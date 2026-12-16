import SurfaceAngularDisksOffZero
import SurfaceDiskRadii
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory TauCeti Complex Filter Metric
open scoped Manifold ContDiff Real Topology
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem surfaceAngular_signedCoefficient_eq_complexCutoff_offZero
    (f : M → ℂ) (ψ : M → ℝ)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun x => ψ x • surfaceAngularForm f x))
    (β : RoughForm (𝓡∂ 2) M ℝ 2) (x : M) {y : E₂}
    (hy : y ∈ interior (extChartAt (𝓡∂ 2) x).target)
    (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f ((extChartAt (𝓡∂ 2) x).symm z))
    (hβ : β ((extChartAt (𝓡∂ 2) x).symm y) =
      mextDeriv (fun x => ψ x • surfaceAngularForm f x) ((extChartAt (𝓡∂ 2) x).symm y))
    (G : ℂ → ℂ) (χ : ℂ → ℝ)
    (hG : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ G (euclideanTwoToComplex z))
    (hfcoord : (fun z => f ((extChartAt (𝓡∂ 2) x).symm z)) =ᶠ[𝓝 y]
      (fun z => G (euclideanTwoToComplex z)))
    (hψcoord : (fun z => ψ ((extChartAt (𝓡∂ 2) x).symm z)) =ᶠ[𝓝 y]
      (fun z => χ (euclideanTwoToComplex z))) :
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
      extDeriv (fun v => (χ (euclideanTwoToComplex v) •
        (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
          (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
            euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  rw [RoughForm.signedInChartAt_one, indicator_of_mem (interior_subset hy)]
  have hb : β.inChartAt x y = (mextDeriv (fun x => ψ x • surfaceAngularForm f x)).inChartAt x y := by
    ext v
    simp only [RoughForm.inChartAt_apply]
    rw [hβ]
  rw [hb, surfaceAngularCutoff_inChartAt_extDeriv_offZero ψ hφ x hy hf]
  have he : extDeriv (fun z => ψ ((extChartAt (𝓡∂ 2) x).symm z) •
      (planarAngularForm (f ((extChartAt (𝓡∂ 2) x).symm z))).compContinuousLinearMap
        (fderiv ℝ (f ∘ (extChartAt (𝓡∂ 2) x).symm) z)) y =
    extDeriv (fun z => χ (euclideanTwoToComplex z) •
      (planarAngularForm (G (euclideanTwoToComplex z))).compContinuousLinearMap
        (fderiv ℝ (fun v : E₂ => G (euclideanTwoToComplex v)) z)) y := by
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [hfcoord, hψcoord, (hfcoord.fderiv (𝕜 := ℝ))] with z hz hχ hd
    change fderiv ℝ (f ∘ (extChartAt (𝓡∂ 2) x).symm) z = _ at hd
    rw [hz, hχ, hd]
  rw [he, euclideanTwo_cutoff_pullback_extDeriv G χ hG]
  congr 1
  funext i
  fin_cases i <;> rfl

-- The complex reading of a smooth surface function is smooth at interior chart points.
theorem surfaceChart_complexReading_contDiffAt_of_contMDiffAt
    (f : M → ℂ) (x : M) {y : E₂}
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f ((extChartAt (𝓡∂ 2) x).symm y))
    (hy : y ∈ interior (extChartAt (𝓡∂ 2) x).target) :
    ContDiffAt ℝ 2
      (fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w)))
      (euclideanTwoToComplex y) := by
  have hs : (extChartAt (𝓡∂ 2) x).target ∈ 𝓝 y :=
    mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hj : ContMDiffAt 𝓘(ℝ, E₂) (𝓡∂ 2) 2 (extChartAt (𝓡∂ 2) x).symm y :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡∂ 2) (n := 2) x (interior_subset hy))).contMDiffAt hs
  have hc : ContDiffAt ℝ 2 (fun z : E₂ => f ((extChartAt (𝓡∂ 2) x).symm z)) y :=
    (hf.comp y hj).contDiffAt
  have hc' : ContDiffAt ℝ 2 (fun z : E₂ => f ((extChartAt (𝓡∂ 2) x).symm z))
      (euclideanTwoToComplex.symm (euclideanTwoToComplex y)) := by simpa using hc
  have hh := hc'.comp (euclideanTwoToComplex y)
    euclideanTwoToComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  simpa only [euclideanTwoToComplex.symm_apply_apply, Function.comp_def] using hh


theorem surfaceAngular_signedCoefficient_eq_canonicalComplexCutoff_offZero
    (f : M → ℂ) (ψ : M → ℝ)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun x => ψ x • surfaceAngularForm f x))
    (β : RoughForm (𝓡∂ 2) M ℝ 2) (x : M) {y : E₂}
    (hy : y ∈ interior (extChartAt (𝓡∂ 2) x).target)
    (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f ((extChartAt (𝓡∂ 2) x).symm z))
    (hβ : β ((extChartAt (𝓡∂ 2) x).symm y) =
      mextDeriv (fun x => ψ x • surfaceAngularForm f x) ((extChartAt (𝓡∂ 2) x).symm y))
    :
    let G := fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    let χ := fun w : ℂ => ψ ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
      extDeriv (fun v => (χ (euclideanTwoToComplex v) •
        (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
          (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
            euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  have hG : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ
      (fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w)))
      (euclideanTwoToComplex z) := by
    filter_upwards [isOpen_interior.mem_nhds hy, hf] with z hz hzf
    exact (surfaceChart_complexReading_contDiffAt_of_contMDiffAt f x hzf hz).differentiableAt (by norm_num)
  dsimp only
  apply surfaceAngular_signedCoefficient_eq_complexCutoff_offZero f ψ hφ β x hy hf hβ
    (fun w => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w)))
    (fun w => ψ ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))) hG
  · exact Filter.Eventually.of_forall (fun z => by simp)
  · exact Filter.Eventually.of_forall (fun z => by simp)


theorem InteriorCoordinateDisk.coefficient_eq_complexCutoff_on_annulus_offZero
    {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {b : ℝ} (hb : b < d.radius)
    (f : M → ℂ) (hfcont : Continuous f)
    (hf : ∀ z, f z ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f z) (ψ : M → ℝ)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun z => ψ z • surfaceAngularForm f z))
    (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hread : ∀ z ∈ d.openDisk, β z = mextDeriv (fun w => ψ w • surfaceAngularForm f w) z)
    {y : E₂} (hy : ‖euclideanTwoToComplex y -
      euclideanTwoToComplex ((extChartAt (𝓡∂ 2) x) x)‖ ≤ b)
    (hy0 : f ((extChartAt (𝓡∂ 2) x).symm y) ≠ 0) :
    let G := fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    let χ := fun w : ℂ => ψ ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
      extDeriv (fun v => (χ (euclideanTwoToComplex v) •
        (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
          (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
            euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  let J := extChartAt (𝓡∂ 2) x
  have he : ‖euclideanTwoToComplex y - euclideanTwoToComplex (J x)‖ = dist y (J x) := by
    simpa only [dist_eq_norm] using euclideanTwoToComplex.isometry.dist_eq y (J x)
  have hyball : y ∈ ball (J x) d.radius := mem_ball.mpr (lt_of_le_of_lt (he ▸ hy) hb)
  have hsub : ball (J x) d.radius ⊆ J.target := by
    simpa only [J, extChartAt, hd] using (ball_subset_closedBall.trans d.ball_target)
  have hyi : y ∈ interior J.target := interior_maximal hsub isOpen_ball hyball
  have hyd : J.symm y ∈ d.openDisk := by
    refine ⟨y, ?_, ?_⟩
    · simpa only [J, extChartAt, hd] using hyball
    · simp only [J, extChartAt, hd]
  have ht : J.target ∈ 𝓝 y := mem_of_superset (isOpen_interior.mem_nhds hyi) interior_subset
  have hc : ContinuousAt (fun z => f (J.symm z)) y :=
    hfcont.continuousAt.comp ((continuousOn_extChartAt_symm x).continuousAt ht)
  have hnonzero : ∀ᶠ z in 𝓝 y, f (J.symm z) ≠ 0 := by
    have hn : ∀ᶠ w : ℂ in 𝓝 (f (J.symm y)), w ≠ 0 := isOpen_ne.mem_nhds hy0
    exact hc.tendsto.eventually hn
  have hfnear : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f (J.symm z) :=
    hnonzero.mono (fun z hz => hf _ hz)
  exact surfaceAngular_signedCoefficient_eq_canonicalComplexCutoff_offZero f ψ hφ β x hyi hfnear (hread _ hyd)


#print axioms InteriorCoordinateDisk.coefficient_eq_complexCutoff_on_annulus_offZero
#print axioms surfaceAngular_signedCoefficient_eq_canonicalComplexCutoff_offZero
#print axioms surfaceAngular_signedCoefficient_eq_complexCutoff_offZero
#print axioms surfaceChart_complexReading_contDiffAt_of_contMDiffAt
end PLaplaceGenus
