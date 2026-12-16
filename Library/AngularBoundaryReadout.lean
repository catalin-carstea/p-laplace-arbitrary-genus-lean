import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import PlanarAngularForm
noncomputable section
set_option maxHeartbeats 4000000
open Bundle Set Filter TauCeti MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PLaplaceGenus

/-- Positive boundary parametrizations turn the integral of a one-form into
the sum of the windings of the corresponding unit-circle readings. -/
theorem oriented_boundary_integral_eq_sum_windings
    {N κ : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace ℝ N] [IsManifold 𝓘(ℝ) ∞ N] [Fintype κ]
    (l : Manifold.OrientationLift 𝓘(ℝ) N (Fin 1))
    (φ : RoughForm 𝓘(ℝ) N ℝ 1) (hφ : IntegrableTopForm φ)
    (Q : κ → ℝ → N) {Z : Set N} (hZ : Z.Finite)
    (himage : (⋃ i, Q i '' Ioo (0 : ℝ) 1) = Zᶜ)
    (hdisj : Pairwise (fun i j => Disjoint (Q i '' Ioo (0 : ℝ) 1) (Q j '' Ioo (0 : ℝ) 1)))
    (hinj : ∀ i, InjOn (Q i) (Ioo (0 : ℝ) 1))
    (e : ∀ i t, ℝ ≃L[ℝ] TangentSpace 𝓘(ℝ) (Q i t))
    (hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Q i) t
      ((e i t).toContinuousLinearMap.comp (NormedSpace.fromTangentSpace t).toContinuousLinearMap))
    (ho : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      Orientation.map (Fin 1) (e i t).toLinearEquiv (Module.Basis.singleton (Fin 1) ℝ).orientation = l.orientationAt (Q i t))
    (F : κ → ℝ → Circle) (hF : ∀ i, ContDiff ℝ 1 (fun t => (F i t : ℂ)))
    (z : κ → Circle) (γ : ∀ i, Path (z i) (z i))
    (hγ : ∀ i (t : ↥unitInterval), γ i t = F i t)
    (hread : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      φ (Q i t) (fun j => e i t ((Module.Basis.singleton (Fin 1) ℝ) j)) =
        planarAngularForm (F i t) (fun _ => deriv (fun u => (F i u : ℂ)) t)) :
    integralTopForm (Manifold.Orientation.mk l) φ =
      (2 * Real.pi) * ∑ i, (circleWinding (γ i) : ℝ) := by
  have h := integralTopForm_eq_oriented_parametrizations l (Module.Basis.singleton (Fin 1) ℝ) φ hφ
    measurableSet_Ioo hZ himage hdisj hinj e hd ho
  rw [h.2, Module.Basis.addHaar_singleton, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hInt : (∫ t in Ioo (0 : ℝ) 1, φ (Q i t)
      (fun j => e i t ((Module.Basis.singleton (Fin 1) ℝ) j))) =
      ∫ t in (0 : ℝ)..1, planarAngularForm (F i t) (fun _ => deriv (fun u => (F i u : ℂ)) t) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo (hread i)
  rw [hInt]
  have hw := circleWinding_eq_integral_planarAngularForm (F i) (hF i) (γ i) (hγ i)
  simpa only [mul_comm] using ((eq_div_iff (by positivity : (2 * Real.pi) ≠ 0)).mp hw).symm

#print axioms oriented_boundary_integral_eq_sum_windings
end PLaplaceGenus
