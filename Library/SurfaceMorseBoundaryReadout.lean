import SurfaceMorseCriticalSum
import SurfaceDevelopingCovector
import SurfacePositiveCircleIndex

noncomputable section

set_option maxHeartbeats 4500000

open Bundle Set Filter Function TauCeti MeasureTheory Complex
open scoped Manifold ContDiff BigOperators Real Topology

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]
local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) := isManifold_boundary M

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private theorem Data.pullback_definingFunction_eventuallyEq_on_boundary
    (d : Data M) (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯)
    (hg : EqOn g d.signedDefiningFunction {q | time q ≤ d.a / 2})
    (x : (𝓡∂ 2).boundary M) :
    (g ∘ d.inclusion) =ᶠ[𝓝 (x : M)] (fun y => -d.f y) := by
  have hx : d.f x = 0 := by
    have hxi : (x : M) ∉ (𝓡∂ 2).interior M :=
      fun h => Set.disjoint_left.mp ((𝓡∂ 2).disjoint_interior_boundary) h x.property
    exact le_antisymm (le_of_not_gt (fun h => hxi ((d.pos_iff x).mp h))) (d.nonneg x)
  have hlt : d.f x < d.a / 2 := by rw [hx]; linarith [d.width_pos]
  filter_upwards [d.smooth.continuous.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
  exact (hg hy.le).trans (d.signedDefiningFunction_inclusion y)

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
theorem Data.developingCovector_morse_eq_defining_on_boundary
    (d : Data M) (κ : M → E) (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯)
    (hg : EqOn g d.signedDefiningFunction {q | time q ≤ d.a / 2})
    (x : (𝓡∂ 2).boundary M) :
    surfaceDevelopingCovector κ (g ∘ d.inclusion) x =
      surfaceDevelopingCovector κ (fun y => -d.f y) x := by
  have hd : (mfderiv HS 𝓘(ℝ) (g ∘ d.inclusion) (x : M) : E →L[ℝ] ℝ) =
      (mfderiv HS 𝓘(ℝ) (fun y => -d.f y) (x : M) : E →L[ℝ] ℝ) := by
    exact Filter.EventuallyEq.mfderiv_eq (I := HS) (I' := 𝓘(ℝ))
      (d.pullback_definingFunction_eventuallyEq_on_boundary g hg x)
  unfold surfaceDevelopingCovector
  rw [hd]

/-- Obtain the Euler readout of the actual signed defining covector once
the signed local winding on the preferred coordinate disk is identified. -/
theorem Data.exists_boundary_definingCovector_winding_eq_euler_of_local
    {κ : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (d : Data M) (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (hkI : ∀ x, Injective (mfderiv HS (𝓡 2) k x))
    (e : κ → Circle → ((𝓡∂ 2).boundary M))
    (heinj : ∀ i, Function.Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (Set.range (e i)) (Set.range (e j))))
    (hecover : (⋃ i, Set.range (e i)) = Set.univ)
    (hesmooth : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (e i))
    (hpos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y)
    (hlocal : ∀ (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯), IsMorse (𝓡 2) g →
      let f := surfaceDevelopingCovector k (g ∘ d.inclusion)
      ∀ {x : M}, f x = 0 → ∀ (D : InteriorCoordinateDisk x),
        D.chart = chartAt H x → D.closedDisk ∩ {y | f y = 0} = {x} →
        ∀ (l : Manifold.OrientationLift HS M (Fin 2)), o = Manifold.Orientation.mk l →
        ∀ {r : ℝ}, 0 < r → r < D.radius → ∀ {z : Circle} (γ : Path z z),
          (∀ t : ↥unitInterval, (γ t : ℂ) =
            (let J := extChartAt HS x
             let G := fun w : ℂ => f (J.symm (euclideanTwoToComplex.symm w))
             let z₀ := euclideanTwoToComplex (J x)
             let q := circleMap z₀ r ((2 * Real.pi) * (t : ℝ) - Real.pi)
             G q / ‖G q‖)) →
          (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
            (l.signAt x x : ℤ) * circleWinding γ =
              (-1 : ℤ)^manifoldMorseIndex (𝓡 2) g (d.inclusion x)) :
    ∃ (hCW : FiniteCWType M) (z : κ → Circle) (η : ∀ i, Path (z i) (z i)),
      (∀ i t, (η i t : ℂ) =
        (let X := surfaceDevelopingCovector k (fun y => -d.f y) (e i (standardBoundaryCircle t))
         X / ‖X‖)) ∧
      (∑ i, circleWinding (η i)) = @eulerChar M _ hCW := by
  classical
  obtain ⟨hCW,g,hfin,hg,hgEq,hint,hχ⟩ := d.exists_morseEulerCharacteristic_eq_sum
  let f := surfaceDevelopingCovector k (g ∘ d.inclusion)
  have hZ : {x | f x = 0} = criticalPoints HS (g ∘ d.inclusion) := by
    ext x
    exact surfaceDevelopingCovector_eq_zero_iff k hkI _ x
  have hF : ContMDiff HS 𝓘(ℝ, ℂ) ∞ f :=
    contMDiff_surfaceDevelopingCovector k hk hkI (g.contMDiff.comp d.smooth_inclusion)
  have hfin' : {x | f x = 0}.Finite := hZ.symm ▸ hfin
  obtain ⟨F,z,η,_,hFn,hη,D,l,r,F',z',γ,hl,hD,hr,hDzero,hF',hγ,hsum⟩ :=
    surfaceAngular_positive_circle_components_index_offZero o lb hlb f hF.continuous
      (fun x _ => hF.contMDiffAt.of_le (by simp)) hfin' (hZ.symm ▸ hint)
      e heinj hedisj hecover hesmooth hpos
  refine ⟨hCW,z,η,?_,?_⟩
  · intro i t
    rw [hη i t, hFn i t]
    dsimp only [f]
    rw [d.developingCovector_morse_eq_defining_on_boundary k g hgEq]
  · let _ := hfin'.fintype
    let _ := hfin.fintype
    have ho (x : {x | f x = 0}) :
        (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ)
          * (l.signAt (x : M) (x : M) : ℤ) * circleWinding (γ x) =
            (-1 : ℤ)^manifoldMorseIndex (𝓡 2) g (d.inclusion x) := by
      apply hlocal g hg x.property (D x) (hD x) (hDzero x) l hl (hr x).1 (hr x).2 (γ x)
      intro t
      rw [hγ x t, hF' x t]
    calc
      (∑ i, circleWinding (η i)) =
          ∑ x : {x | f x = 0}, (-1 : ℤ)^manifoldMorseIndex (𝓡 2) g (d.inclusion x) :=
        hsum.trans (Finset.sum_congr rfl fun x _ => ho x)
      _ = ∑ x : criticalPoints HS (g ∘ d.inclusion),
          (-1 : ℤ)^manifoldMorseIndex (𝓡 2) g (d.inclusion x) :=
        Finset.sum_equiv (Set.equivOfEq hZ) (fun _ => by simp) (fun _ _ => rfl)
      _ = @eulerChar M _ hCW := hχ.symm

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.developingCovector_morse_eq_defining_on_boundary
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_boundary_definingCovector_winding_eq_euler_of_local
