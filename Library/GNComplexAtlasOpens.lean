import GNComplexAtlasIsothermal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Gunning–Narasimhan E1 on an open subset (the punctured double)

For an open subset `U` of the almost complex surface `X` (on the double: `Punctured d b`),
positive isothermal charts for `J` restricted to `U` exist at every point of `U`, in the
plane-valued form of the endpoint proposal, with the positivity
`0 < det (dφ v, dφ (J v))` for `v ≠ 0`.

The complex structure of `U` is `Opens (CRSurface A)` with Mathlib's open-subset charts.
-/

open Set Function Metric Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace PLaplaceGenus.ComplexAtlas

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  {J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
    (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)}

/-- Cauchy–Riemann equations for a plane endomorphism give a positive determinant on the
frame `(v, J v)`. -/
theorem det_pos_of_cr {D : EM →L[ℝ] EM} (hD : Injective D) {v Jv : EM}
    (h0 : D Jv 0 = -(D v 1)) (h1 : D Jv 1 = D v 0) (hv : v ≠ 0) :
    0 < D v 0 * D Jv 1 - D v 1 * D Jv 0 := by
  rw [h0, h1]
  have hne : D v ≠ 0 := fun h => hv (hD (by rw [h, map_zero]))
  have : D v 0 ≠ 0 ∨ D v 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    ext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2
  rcases this with h | h
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (D v 1)]
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (D v 0)]

/-- **E1 on an open subset (endpoint shape).** For `U` open in the almost complex surface
`X`, every point of `U` has a smooth plane-valued chart on `U`, injective with open image
and injective derivative, satisfying the Cauchy–Riemann equations for `J` and positively
oriented on the frames `(v, J v)`. -/
theorem exists_isothermalChart_opens (hJ : ∀ x v, J x (J x v) = -v) (U : Opens X) (q₀ : U) :
    ∃ (V : Set U) (φ : U → EM), IsOpen V ∧ q₀ ∈ V ∧ InjOn φ V ∧ IsOpen (φ '' V) ∧
      ContMDiffOn I₂ I₂ ∞ φ V ∧ (∀ q ∈ V, Injective (mfderiv I₂ I₂ φ q)) ∧
      (∀ q ∈ V, ∀ v : EM,
        planeDeriv φ q (J q.val v) 0 = -(planeDeriv φ q v 1) ∧
          planeDeriv φ q (J q.val v) 1 = planeDeriv φ q v 0) ∧
      ∀ q ∈ V, ∀ v : EM, v ≠ 0 →
        0 < planeDeriv φ q v 0 * planeDeriv φ q (J q.val v) 1 -
          planeDeriv φ q v 1 * planeDeriv φ q (J q.val v) 0 := by
  obtain ⟨e, he0, he⟩ := exists_crChart J hJ q₀.val
  obtain ⟨_, _, h3, h4, h5⟩ := he.planeChart_spec
  set ψ := IsCRChart.planeChart e
  set V : Set U := Subtype.val ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage continuous_subtype_val
  -- derivative of the restriction
  have hdiff : ∀ q ∈ V, MDifferentiableAt I₂ I₂ ψ q.val := fun q hq =>
    (h3.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hD : ∀ q ∈ V, ∀ v : EM, planeDeriv (ψ ∘ Subtype.val) q v = planeDeriv ψ q.val v := by
    intro q hq v
    have hcomp := mfderiv_comp (I := I₂) (I' := I₂) (I'' := I₂) q (hdiff q hq)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have hval : (mfderiv I₂ I₂ (Subtype.val : U → X) q : EM →L[ℝ] EM) v = v := by
      rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
    unfold planeDeriv
    rw [hcomp]
    change (mfderiv I₂ I₂ ψ q.val : EM →L[ℝ] EM)
      ((mfderiv I₂ I₂ (Subtype.val : U → X) q : EM →L[ℝ] EM) v) = _
    rw [hval]
    rfl
  have hinj : ∀ q ∈ V, Injective (planeDeriv (ψ ∘ Subtype.val) q) := by
    intro q hq a b hab
    rw [hD q hq, hD q hq] at hab
    exact h4 q.val hq hab
  have hcr : ∀ q ∈ V, ∀ v : EM,
      planeDeriv (ψ ∘ Subtype.val) q (J q.val v) 0 =
          -(planeDeriv (ψ ∘ Subtype.val) q v 1) ∧
        planeDeriv (ψ ∘ Subtype.val) q (J q.val v) 1 =
          planeDeriv (ψ ∘ Subtype.val) q v 0 := by
    intro q hq v
    set Jq : EM →L[ℝ] EM := J q.val
    change planeDeriv (ψ ∘ Subtype.val) q (Jq v) 0 = -(planeDeriv (ψ ∘ Subtype.val) q v 1) ∧
      planeDeriv (ψ ∘ Subtype.val) q (Jq v) 1 = planeDeriv (ψ ∘ Subtype.val) q v 0
    rw [hD q hq, hD q hq]
    exact h5 q.val hq v
  refine ⟨V, ψ ∘ Subtype.val, hV, he0, ?_, ?_, ?_, hinj, hcr, ?_⟩
  · intro a ha b hb hab
    exact Subtype.val_injective (e.injOn ha hb (cplx.symm.injective hab))
  · have himg : (ψ ∘ Subtype.val) '' V = cplx.symm '' (e '' (e.source ∩ (U : Set X))) := by
      ext y
      simp only [mem_image, comp_apply, V, mem_preimage, mem_inter_iff, ψ,
        IsCRChart.planeChart]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨e q.val, ⟨q.val, ⟨hq, q.2⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, ⟨hx, hxU⟩, rfl⟩, rfl⟩
        exact ⟨⟨x, hxU⟩, hx, rfl⟩
    rw [himg]
    exact cplx.symm.toHomeomorph.isOpenMap _
      (e.isOpen_image_of_subset_source (e.open_source.inter U.isOpen) inter_subset_left)
  · exact h3.comp (contMDiff_subtype_val.contMDiffOn) (fun q hq => hq)
  · intro q hq v hv
    obtain ⟨c0, c1⟩ := hcr q hq v
    exact det_pos_of_cr (hinj q hq) c0 c1 hv

end PLaplaceGenus.ComplexAtlas

#print axioms PLaplaceGenus.ComplexAtlas.exists_isothermalChart_opens
