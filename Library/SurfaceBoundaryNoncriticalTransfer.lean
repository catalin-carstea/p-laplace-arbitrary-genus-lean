import SurfaceContinuousBoundaryIndex

noncomputable section

open Bundle Set Function TauCeti Complex unitInterval
open scoped Manifold ContDiff BigOperators

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) :=
  isManifold_boundary M

set_option maxHeartbeats 4500000 in
/-- On one surface, a nonzero field and a field with strictly negative
interior indices cannot have different zero sets when their boundary
values are joined by a nonvanishing straight-line homotopy. -/
theorem surfaceNoncritical_of_boundary_segment_of_negative_indices
    {κ : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (a b : M → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hrega : ∀ x ∈ (𝓡∂ 2).interior M, a x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 a x)
    (hregb : ∀ x ∈ (𝓡∂ 2).interior M, b x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 b x)
    (ha₀ : ∀ x, a x ≠ 0)
    (hbfin : {x | b x = 0}.Finite) (hbint : {x | b x = 0} ⊆ (𝓡∂ 2).interior M)
    (e : κ → Circle → ((𝓡∂ 2).boundary M))
    (heinj : ∀ i, Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hecover : (⋃ i, range (e i)) = univ)
    (hesmooth : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (e i))
    (hpos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y)
    (hseg : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ t : I, a x + (t : ℝ) • (b x - a x) ≠ 0)
    (hindex : ∀ x, b x = 0 → ∀ (d : InteriorCoordinateDisk x),
      d.chart = chartAt (EuclideanHalfSpace 2) x →
      d.closedDisk ∩ {y | b y = 0} = {x} →
      ∀ (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2)), o = Manifold.Orientation.mk l →
      ∀ r, 0 < r → r < d.radius → ∀ (z : Circle) (γ : Path z z),
        (∀ t : I, (γ t : ℂ) = b (surfaceIndexCircle x r t) / ‖b (surfaceIndexCircle x r t)‖) →
        ((l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
          (l.signAt x x : ℤ)) * circleWinding γ < 0) :
    ∀ x, b x ≠ 0 := by
  classical
  have hA : {x | a x = 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr ha₀
  have haFin : {x | a x = 0}.Finite := hA.symm ▸ Set.finite_empty
  have haInt : {x | a x = 0} ⊆ (𝓡∂ 2).interior M := by simp [hA]
  obtain ⟨a',ha'Fin,ha'₀,_,γa,_,la,_,_,ηa,_,_,_,_,haRead,_,haSum⟩ :=
    surfaceContinuousBoundary_winding_eq_signed_local_sum o lb hlb a ha hrega haFin haInt
      e heinj hedisj hecover hesmooth hpos
  obtain ⟨b',hb'Fin,hb'₀,_,γb,d,lb',r,z,ηb,hlb',hd,hr,hisol,hbRead,hηb,hbSum⟩ :=
    surfaceContinuousBoundary_winding_eq_signed_local_sum o lb hlb b hb hregb hbfin hbint
      e heinj hedisj hecover hesmooth hpos
  have haSum0 : ∑ i, circleWinding (γa i) = 0 := by
    rw [haSum]
    apply Finset.sum_eq_zero
    intro i _
    exact (ha₀ i ((ha'₀ i).mp i.property)).elim
  have heq (i : κ) : circleWinding (γa i) = circleWinding (γb i) := by
    have hstd : Continuous standardBoundaryCircle :=
      Circle.exp.continuous.comp (continuous_const.mul continuous_id)
    let c : C(I,M) := ⟨fun t => e i (standardBoundaryCircle t),
      continuous_subtype_val.comp ((hesmooth i).continuous.comp
        (hstd.comp continuous_subtype_val))⟩
    have hc : c 0 = c 1 := congrArg (fun z : Circle => ((e i z : (𝓡∂ 2).boundary M) : M))
      standardBoundaryCircle_endpoints
    obtain ⟨_,γ,hγ,hwind⟩ := closedCurve_winding_eq_of_segment c hc a b ha hb
      (fun s t => hseg (c t) (e i (standardBoundaryCircle t)).property s) (γb i) (hbRead i)
    exact (circleWinding_eq_of_pointwise_eq (γa i) γ
      (fun t => Subtype.ext ((haRead i t).trans (hγ t).symm))).trans hwind
  have hbSum0 : ∑ i, circleWinding (γb i) = 0 := by
    simpa only [heq] using haSum0
  intro x hx
  let j : {x | b' x = 0} := ⟨x, (hb'₀ x).mpr hx⟩
  let _ := hb'Fin.fintype
  have hn (i : {x | b' x = 0}) :
      ((lb'.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
        (lb'.signAt (i : M) (i : M) : ℤ)) * circleWinding (ηb i) < 0 :=
    hindex i ((hb'₀ i).mp i.property) (d i) (hd i) (hisol i) lb' hlb' (r i)
      (hr i).1 (hr i).2 (z i) (ηb i) (hηb i)
  have hneg := Finset.sum_neg (s := (Finset.univ : Finset {x | b' x = 0}))
    (fun i _ => hn i) ⟨j, Finset.mem_univ j⟩
  rw [← hbSum, hbSum0] at hneg
  exact (lt_irrefl 0 hneg)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceNoncritical_of_boundary_segment_of_negative_indices
