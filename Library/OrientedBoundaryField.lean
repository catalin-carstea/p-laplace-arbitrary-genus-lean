import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff BigOperators

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓘(ℝ, E₁)

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace E₁ N] [IsManifold I₁ ∞ N]

/-- A smooth oriented one-dimensional manifold admits a smooth
nowhere-zero field whose direction induces the given orientation. -/
theorem exists_positive_boundaryTangentField
    (o : Manifold.Orientation I₁ N (Fin 1)) :
    ∃ v : (x : N) → TangentSpace I₁ x,
      ContMDiff I₁ (I₁).tangent ∞ (fun x => (⟨x,v x⟩ : TangentBundle I₁ N)) ∧
      (∀ x, v x ≠ 0) ∧
      ∀ x (b : Module.Basis (Fin 1) ℝ (TangentSpace I₁ x)) (r : ℝ),
        0 < r → b 0 = r • v x → b.orientation = o.orientationAt x := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I₁) (n := ⊤) (F := E₁)
    (E := fun x : N => TangentSpace I₁ x)
  let _ : RiemannianBundle (fun x : N => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : N => TangentSpace I₁ x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsManifold I₁ (∞ + 1) N := by simpa using (inferInstance : IsManifold I₁ ∞ N)
  let α := riemannianVolumeForm o
  have hα : IsSmoothForm I₁ ∞ α := isSmoothForm_riemannianVolumeForm o
  have hn (x : N) : α.metricDual x ≠ 0 := by
    intro h
    have hz := RoughForm.metricDual_eq_zero_iff.mp h
    let b : Module.Basis (Fin 1) ℝ (TangentSpace I₁ x) :=
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    let _ := o.fact_finrank_tangentSpace x
    have hv : α x b ≠ 0 := by
      rw [show α = riemannianVolumeForm o from rfl, riemannianVolumeForm_apply]
      exact Orientation.volumeForm_apply_ne_zero_iff.mpr b.linearIndependent
    exact hv (by simp [hz])
  refine ⟨α.metricDual,hα.contMDiff_metricDual,hn,fun x b r hr hb => ?_⟩
  have he : (b : Fin 1 → TangentSpace I₁ x) = fun i => r • (![α.metricDual x] : Fin 1 → TangentSpace I₁ x) i := by
    funext i
    fin_cases i
    exact hb
  have hp : 0 < α x b := by
    rw [he, (α x).map_smul_univ (fun _ => r), RoughForm.apply_metricDual]
    simpa using mul_pos hr (pow_pos (norm_pos_iff.mpr (hn x)) 2)
  let _ := o.fact_finrank_tangentSpace x
  rw [show α = riemannianVolumeForm o from rfl, riemannianVolumeForm_apply] at hp
  exact Orientation.volumeForm_apply_pos_iff.mp hp

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_positive_boundaryTangentField
