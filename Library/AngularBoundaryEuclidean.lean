import AngularBoundaryReadout
noncomputable section
set_option maxHeartbeats 4000000
open Bundle Set Filter TauCeti MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PLaplaceGenus
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
def surfaceBoundaryBasis : Module.Basis (Fin 1) ℝ E₁ := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
def surfaceBoundaryCoordinate : E₁ ≃L[ℝ] ℝ :=
  (surfaceBoundaryBasis.equiv (Module.Basis.singleton (Fin 1) ℝ) (Equiv.refl _)).toContinuousLinearEquiv
private theorem map_surfaceBoundaryBasis : surfaceBoundaryBasis.map surfaceBoundaryCoordinate.toLinearEquiv = Module.Basis.singleton (Fin 1) ℝ := by
  ext i
  exact Module.Basis.equiv_apply surfaceBoundaryBasis i (Module.Basis.singleton (Fin 1) ℝ) (Equiv.refl _)
private theorem map_surfaceBoundaryBasis_addHaar : Measure.map surfaceBoundaryCoordinate surfaceBoundaryBasis.addHaar = volume := by
  rw [Module.Basis.map_addHaar, map_surfaceBoundaryBasis, Module.Basis.addHaar_singleton]

/-- Boundary readout with the actual one-dimensional Euclidean model used by
the boundary of a half-space surface. -/
theorem euclidean_boundary_integral_eq_sum_windings
    {N κ : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace E₁ N] [IsManifold 𝓘(ℝ, E₁) ∞ N] [Fintype κ]
    (l : Manifold.OrientationLift 𝓘(ℝ, E₁) N (Fin 1))
    (φ : RoughForm 𝓘(ℝ, E₁) N ℝ 1) (hφ : IntegrableTopForm φ)
    (Q : κ → E₁ → N) {Z : Set N} (hZ : Z.Finite)
    (himage : (⋃ i, Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1)) = Zᶜ)
    (hdisj : Pairwise (fun i j => Disjoint (Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))
      (Q j '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))))
    (hinj : ∀ i, InjOn (Q i) (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))
    (e : ∀ i t, E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q i t))
    (hd : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Q i) t
      ((e i t).toContinuousLinearMap.comp (NormedSpace.fromTangentSpace t).toContinuousLinearMap))
    (ho : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1,
      Orientation.map (Fin 1) (e i t).toLinearEquiv surfaceBoundaryBasis.orientation = l.orientationAt (Q i t))
    (F : κ → ℝ → Circle) (hF : ∀ i, ContDiff ℝ 1 (fun t => (F i t : ℂ)))
    (z : κ → Circle) (γ : ∀ i, Path (z i) (z i))
    (hγ : ∀ i (t : ↥unitInterval), γ i t = F i t)
    (hread : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1,
      φ (Q i t) (fun j => e i t (surfaceBoundaryBasis j)) =
        planarAngularForm (F i (surfaceBoundaryCoordinate t))
          (fun _ => deriv (fun u => (F i u : ℂ)) (surfaceBoundaryCoordinate t))) :
    integralTopForm (Manifold.Orientation.mk l) φ =
      (2 * Real.pi) * ∑ i, (circleWinding (γ i) : ℝ) := by
  have hD : MeasurableSet (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.preimage surfaceBoundaryCoordinate.continuous.measurable
  have h := integralTopForm_eq_oriented_parametrizations l surfaceBoundaryBasis φ hφ hD hZ himage hdisj hinj e hd ho
  rw [h.2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let g (t : ℝ) := planarAngularForm (F i t) (fun _ => deriv (fun u => (F i u : ℂ)) t)
  have hmap : (∫ t in surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1, g (surfaceBoundaryCoordinate t) ∂surfaceBoundaryBasis.addHaar) =
      ∫ t in Ioo (0 : ℝ) 1, g t := by
    have hm := setIntegral_map_equiv (μ := surfaceBoundaryBasis.addHaar) surfaceBoundaryCoordinate.toHomeomorph.toMeasurableEquiv g (Ioo (0 : ℝ) 1)
    change (∫ t in Ioo (0 : ℝ) 1, g t ∂Measure.map surfaceBoundaryCoordinate surfaceBoundaryBasis.addHaar) =
      ∫ t in surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1, g (surfaceBoundaryCoordinate t) ∂surfaceBoundaryBasis.addHaar at hm
    rw [map_surfaceBoundaryBasis_addHaar] at hm
    exact hm.symm
  have hInt : (∫ t in surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1, φ (Q i t)
      (fun j => e i t (surfaceBoundaryBasis j)) ∂surfaceBoundaryBasis.addHaar) = ∫ t in (0 : ℝ)..1, g t := by
    calc
      _ = ∫ t in surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1, g (surfaceBoundaryCoordinate t) ∂surfaceBoundaryBasis.addHaar :=
        setIntegral_congr_fun hD (hread i)
      _ = ∫ t in Ioo (0 : ℝ) 1, g t := hmap
      _ = ∫ t in (0 : ℝ)..1, g t := by
        rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [hInt]
  change (∫ t in (0 : ℝ)..1, planarAngularForm (F i t) (fun _ => deriv (fun u => (F i u : ℂ)) t)) = _
  have hw := circleWinding_eq_integral_planarAngularForm (F i) (hF i) (γ i) (hγ i)
  simpa only [mul_comm] using ((eq_div_iff (by positivity : (2 * Real.pi) ≠ 0)).mp hw).symm

#print axioms euclidean_boundary_integral_eq_sum_windings
end PLaplaceGenus
