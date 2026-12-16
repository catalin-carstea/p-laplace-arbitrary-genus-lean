import SurfaceActualLocalIndexOffZero
noncomputable section
set_option maxHeartbeats 8000000
open Set Filter Metric TauCeti MeasureTheory Complex
open scoped Manifold ContDiff Topology Real BigOperators
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

theorem surfaceAngularForm_boundary_eq_signed_local_windings_offZero
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (f : M → ℂ) (hfcont : Continuous f)
    (hf : ∀ x, f x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hfin : {x | f x = 0}.Finite) (hint : {x | f x = 0} ⊆ (𝓡∂ 2).interior M) :
    letI := hfin.fintype
    ∃ (d : (x : {x | f x = 0}) → InteriorCoordinateDisk (x : M))
      (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
      (b : {x | f x = 0} → ℝ)
      (F : {x | f x = 0} → ℝ → Circle)
      (z : {x | f x = 0} → Circle) (γ : ∀ i, Path (z i) (z i)),
      o = Manifold.Orientation.mk l ∧
      (∀ i, (d i).chart = chartAt (EuclideanHalfSpace 2) (i : M)) ∧
      (∀ i, 0 < b i ∧ b i < (d i).radius) ∧
      (∀ i, (d i).closedDisk ∩ {x | f x = 0} = {(i : M)}) ∧
      (∀ i t, (F i t : ℂ) =
        (let J := extChartAt (𝓡∂ 2) (i : M)
         let G := fun w : ℂ => f (J.symm (euclideanTwoToComplex.symm w))
         let z₀ := euclideanTwoToComplex (J (i : M))
         G (circleMap z₀ (b i) ((2 * Real.pi) * t - Real.pi)) /
          ‖G (circleMap z₀ (b i) ((2 * Real.pi) * t - Real.pi))‖)) ∧
      (∀ i (t : ↥unitInterval), γ i t = F i t) ∧
      integralTopForm (boundaryOrientation o) (boundaryRestriction (surfaceAngularForm f)) =
        ∑ i : {x | f x = 0}, (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℝ) *
          (l.signAt (i : M) (i : M) : ℝ) * ((2 * Real.pi) * (circleWinding (γ i) : ℝ)) := by
  classical
  let : Fintype {x | f x = 0} := hfin.fintype
  obtain ⟨d, l, W, ψ, β, hl, hdis, hd, hisol, hW, hZW, hWb, hcover, hψ, hψ0, hψ1,
    hβ, hβs, hβread, hsum⟩ := surfaceAngularForm_critical_disks_chart_sum_offZero o f hf hfin hint
  have hnear (i : {x | f x = 0}) : ∀ᶠ z in 𝓝 (i : M), ψ z = 0 :=
    (mem_nhdsSet_iff_forall.mp hψ0) i i.property
  have hcent (i : {x | f x = 0}) : (i : M) ∈ closure W := subset_closure (hZW i.property)
  have hradii := exists_excision_disk_cutoff_radii (fun i : {x | f x = 0} => (i : M))
    d hd hdis hcover hcent ψ hnear
  choose a b ha hab hb himage hψa using hradii
  have hφ : IsSmoothForm (𝓡∂ 2) 1 (fun z => ψ z • surfaceAngularForm f z) :=
    smooth_cutoff_form_of_smooth_off ψ (hψ.of_le (by simp)) hψ0 (surfaceAngularForm f)
      (fun z hz => surfaceAngularForm_smoothAt_of_contMDiffAt (hf z hz) hz)
  have hδ : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ)
      (mextDeriv (fun z => ψ z • surfaceAngularForm f z)) ⊆ closure W :=
    cutoff_mextDeriv_tsupport_subset hZW ψ hψ1 (surfaceAngularForm f)
      (fun z hz => surfaceAngularForm_closedAt_of_contMDiffAt (hf z hz) hz)
  have hsW (i : {x | f x = 0}) : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ closure W :=
    localized_topForm_tsupport_subset_closed (β i) _ isClosed_closure (hβs i) hδ (hβread i)
  have hlocal (i : {x | f x = 0}) := (d i).chartIntegral_eq_actual_local_winding_offZero (hd i) l f hfcont hf
    (by
      intro z hz hzero
      have hz' : z ∈ (d i).closedDisk ∩ {x | f x = 0} := ⟨hz, hzero⟩
      rw [hisol i] at hz'
      exact mem_singleton_iff.mp hz') ψ (hψ.of_le (by simp)) hψ1 hφ (β i) (hβs i) (hsW i)
      (hβread i) (ha i) (hab i) (hb i) (himage i) (hψa i)
  choose F z γ hF hγ hval using hlocal
  refine ⟨d, l, b, F, z, γ, hl, hd, ?_, hisol, hF, hγ, ?_⟩
  · intro i
    exact ⟨lt_trans (ha i) (hab i), hb i⟩
  · rw [hsum]
    apply Finset.sum_congr rfl
    intro i hi
    exact hval i

#print axioms surfaceAngularForm_boundary_eq_signed_local_windings_offZero
end PLaplaceGenus
