import SurfaceAngularCurveHomotopy

noncomputable section

open Bundle Set Filter Function TauCeti Complex unitInterval
open scoped Manifold ContDiff BigOperators Real Topology

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) :=
  isManifold_boundary M

set_option maxHeartbeats 4500000 in
/-- Boundary and local windings of a continuous field obey Stokes when
the field is C² in the interior away from its finite zero set. -/
theorem surfaceContinuousBoundary_winding_eq_signed_local_sum
    {κ : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (f : M → ℂ) (hf : Continuous f)
    (hreg : ∀ x ∈ (𝓡∂ 2).interior M, f x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hfin : {x | f x = 0}.Finite) (hint : {x | f x = 0} ⊆ (𝓡∂ 2).interior M)
    (e : κ → Circle → ((𝓡∂ 2).boundary M))
    (heinj : ∀ i, Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hecover : (⋃ i, range (e i)) = univ)
    (hesmooth : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (e i))
    (hpos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y) :
    ∃ (g : M → ℂ) (hgfin : {x | g x = 0}.Finite), (∀ x, g x = 0 ↔ f x = 0) ∧
    letI := hgfin.fintype
    ∃ (zb : κ → Circle) (γb : ∀ i, Path (zb i) (zb i))
      (d : (x : {x | g x = 0}) → InteriorCoordinateDisk (x : M))
      (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
      (r : {x | g x = 0} → ℝ)
      (zi : {x | g x = 0} → Circle) (γi : ∀ i, Path (zi i) (zi i)),
      o = Manifold.Orientation.mk l ∧
      (∀ i, (d i).chart = chartAt (EuclideanHalfSpace 2) (i : M)) ∧
      (∀ i, 0 < r i ∧ r i < (d i).radius) ∧
      (∀ i, (d i).closedDisk ∩ {x | f x = 0} = {(i : M)}) ∧
      (∀ i (t : I), (γb i t : ℂ) = f (e i (standardBoundaryCircle t)) /
        ‖f (e i (standardBoundaryCircle t))‖) ∧
      (∀ i (t : I), (γi i t : ℂ) = f (surfaceIndexCircle i (r i) t) /
        ‖f (surfaceIndexCircle i (r i) t)‖) ∧
      ∑ i, circleWinding (γb i) =
        ∑ i : {x | g x = 0}, ((l.modelOrientation.signBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
          (l.signAt (i : M) (i : M) : ℤ)) * circleWinding (γi i) := by
  classical
  obtain ⟨g,hg,hgs,hzero,_,hseg⟩ := surfaceAngular_exists_smoothing_near_boundary f hf hreg hint
  have hgfin : {x | g x = 0}.Finite := hfin.subset fun x hx => (hzero x).mp hx
  have hgint : {x | g x = 0} ⊆ (𝓡∂ 2).interior M := fun x hx => hint ((hzero x).mp hx)
  let _ := hgfin.fintype
  obtain ⟨Fb,_,ηb,_,hFb,hηb,d,l,r,Fi,_,ηi,hlo,hd,hr,hisol,hFi,hηi,hsum⟩ :=
    surfaceAngular_positive_circle_components_index_offZero o lb hlb g hg hgs hgfin hgint
      e heinj hedisj hecover hesmooth hpos
  have bcurve (i : κ) : ∃ z : Circle, ∃ γ : Path z z,
      (∀ t : I, (γ t : ℂ) = f (e i (standardBoundaryCircle t)) /
        ‖f (e i (standardBoundaryCircle t))‖) ∧ circleWinding γ = circleWinding (ηb i) := by
    have hstd : Continuous standardBoundaryCircle :=
      Circle.exp.continuous.comp (continuous_const.mul continuous_id)
    let c : C(I,M) := ⟨fun t => e i (standardBoundaryCircle t),
      continuous_subtype_val.comp ((hesmooth i).continuous.comp
        (hstd.comp continuous_subtype_val))⟩
    have hc : c 0 = c 1 := congrArg (fun z : Circle => ((e i z : (𝓡∂ 2).boundary M) : M))
      standardBoundaryCircle_endpoints
    have hz (t : I) : f (c t) ≠ 0 := fun ht =>
      (Set.disjoint_left.mp ((𝓡∂ 2).disjoint_interior_boundary)) (hint ht) (e i (standardBoundaryCircle t)).property
    exact closedCurve_winding_eq_of_segment c hc f g hf hg
      (fun s t => hseg (c t) (hz t) s s.property) (ηb i)
      (fun t => by rw [hηb i t]; exact hFb i t)
  have icurve (i : {x | g x = 0}) : ∃ z : Circle, ∃ γ : Path z z,
      (∀ t : I, (γ t : ℂ) = f (surfaceIndexCircle i (r i) t) /
        ‖f (surfaceIndexCircle i (r i) t)‖) ∧ circleWinding γ = circleWinding (ηi i) := by
    let c : C(I,M) := ⟨fun t => surfaceIndexCircle i (r i) t,
      ((d i).continuous_surfaceIndexCircle (hd i) (hr i).1 (hr i).2).comp continuous_subtype_val⟩
    have hc : c 0 = c 1 := surfaceIndexCircle_endpoints (i : M) (r i)
    have hηc (t : I) : (ηi i t : ℂ) = g (c t) / ‖g (c t)‖ := by
      rw [hηi i t]
      exact hFi i t
    have hz (t : I) : f (c t) ≠ 0 := by
      intro hz
      have hg0 := (hzero (c t)).mpr hz
      have hre := hηc t
      rw [hg0, zero_div] at hre
      have hn := Circle.norm_coe (ηi i t)
      rw [hre, norm_zero] at hn
      norm_num at hn
    exact closedCurve_winding_eq_of_segment c hc f g hf hg
      (fun s t => hseg (c t) (hz t) s s.property) (ηi i) hηc
  choose zb γb hγb hwb using bcurve
  choose zi γi hγi hwi using icurve
  have hzeroSet : {x | f x = 0} = {x | g x = 0} := Set.ext fun x => (hzero x).symm
  refine ⟨g,hgfin,hzero,zb,γb,d,l,r,zi,γi,hlo,hd,hr,?_,hγb,hγi,?_⟩
  · simpa only [hzeroSet] using hisol
  · simpa only [hwb, hwi] using hsum

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceContinuousBoundary_winding_eq_signed_local_sum
