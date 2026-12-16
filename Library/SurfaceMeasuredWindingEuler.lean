import SurfaceMorseNormalWinding
import SurfaceContinuousBoundaryIndex

noncomputable section

set_option maxHeartbeats 4500000

open Bundle Set Filter Function TauCeti MeasureTheory
open scoped Manifold ContDiff BigOperators Real Topology InnerProduct InnerProductSpace

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]
local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) := isManifold_boundary M


/-- With the actual continuous fixed-frame field, the measured
winding equals its interior index sum minus Euler characteristic.
The field regularity, local index read, and measured sign are the PDE inputs. -/
theorem Data.exists_measuredWinding_eq_indexSum_sub_euler_of_field
    {κ : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (d : Data M) (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation k x)
    (e : κ → Circle → ((𝓡∂ 2).boundary M))
    (heinj : ∀ i, Function.Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (Set.range (e i)) (Set.range (e j))))
    (hecover : (⋃ i, Set.range (e i)) = Set.univ)
    (hesmooth : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (e i))
    (hpos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y)
    {n₀ : κ → Circle} (n : ∀ i, Path (n₀ i) (n₀ i))
    (hn : ∀ i (t : ↥unitInterval),
      let x := e i (standardBoundaryCircle t)
      ∀ v : TangentSpace (𝓡 1) x,
        ⟪(n i t : ℂ),euclideanTwoToComplex (mfderiv HS (𝓡 2) k x
          (mfderiv (𝓡 1) HS (Subtype.val : (𝓡∂ 2).boundary M → M) x v))⟫_ℝ = 0)
    (F : M → ℂ) (hF : Continuous F)
    (hFreg : ∀ x ∈ (𝓡∂ 2).interior M, F x ≠ 0 → ContMDiffAt HS 𝓘(ℝ, ℂ) 2 F x)
    (hfin : {x | F x = 0}.Finite) (hint : {x | F x = 0} ⊆ (𝓡∂ 2).interior M)
    (index : M → ℤ)
    (hindex : ∀ x, F x = 0 → ∀ (D : InteriorCoordinateDisk x),
      D.chart = chartAt H x → D.closedDisk ∩ {y | F y = 0} = {x} →
      ∀ (l : Manifold.OrientationLift HS M (Fin 2)), o = Manifold.Orientation.mk l →
      ∀ r, 0 < r → r < D.radius → ∀ (z : Circle) (γ : Path z z),
      (∀ t : ↥unitInterval, (γ t : ℂ) = F (surfaceIndexCircle x r t) / ‖F (surfaceIndexCircle x r t)‖) →
      (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
        (l.signAt x x : ℤ) * circleWinding γ = index x)
    (j a b : κ → C(↥unitInterval, ℝ))
    (hj : ∀ i, j i 0 = j i 1) (ha : ∀ i, a i 0 = a i 1) (hb : ∀ i, b i 0 = b i 1)
    (hsgn : ∀ i t, b i t ≠ 0 ∨ 0 < j i t * a i t)
    (hframe : ∀ i (t : ↥unitInterval), F (e i (standardBoundaryCircle t)) =
      (n i t : ℂ) * Complex.mk (a i t) (b i t)) :
    let _ := hfin.fintype
    ∃ (hCW : FiniteCWType M) (z : κ → Circle) (m : ∀ i, Path (z i) (z i)),
      (∀ i t, (m i t : ℂ) =
        Complex.mk (j i t) (b i t) / ‖Complex.mk (j i t) (b i t)‖) ∧
      (∑ i, circleWinding (m i)) = (∑ w : {x | F x = 0}, index w) - @eulerChar M _ hCW := by
  classical
  let _ := hfin.fintype
  obtain ⟨G,hGfin,hzero,zX,X,D,l,r,zI,γI,hl,hD,hr,hi,hX,hγI,hsum⟩ :=
    surfaceContinuousBoundary_winding_eq_signed_local_sum o lb hlb F hF hFreg hfin hint
      e heinj hedisj hecover hesmooth hpos
  let _ := hGfin.fintype
  have hZ : {x | G x = 0} = {x | F x = 0} := Set.ext hzero
  have hsum' : (∑ i, circleWinding (X i)) = ∑ w : {x | F x = 0}, index w := by
    rw [hsum]
    calc
      _ = ∑ w : {x | G x = 0}, index w :=
        Finset.sum_congr rfl fun w _ =>
          hindex w ((hzero w).mp w.property) (D w) (hD w) (hi w) l hl
            (r w) (hr w).1 (hr w).2 (zI w) (γI w) (hγI w)
      _ = _ := Finset.sum_equiv (Set.equivOfEq hZ) (fun _ => by simp) (fun _ _ => rfl)
  choose zm zv m v hm hv hmv using fun i => boundary_sign_winding_eq (j i) (a i) (b i)
    (hj i) (ha i) (hb i) (hsgn i)
  have hx : ∀ i t, X i t = n i t * v i t := by
    intro i t
    apply Subtype.ext
    change (X i t : ℂ) = (n i t : ℂ) * (v i t : ℂ)
    rw [hX, hframe, hv, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  obtain ⟨hCW,hwm⟩ := d.exists_measuredWinding_eq_indexSum_sub_euler
    o lb hlb k hk hko e heinj hedisj hecover hesmooth hpos n hn
    j a b hj ha hb hsgn X v m hx hv hm (fun w : {x | F x = 0} => index (w : M)) hsum'
  exact ⟨hCW,zm,m,hm,hwm⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_measuredWinding_eq_indexSum_sub_euler_of_field
