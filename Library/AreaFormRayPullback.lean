import OrientedBilinearRay

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- Pullback of both arguments of a bilinear form. -/
def pullBilinear (L : V →L[ℝ] W) (A : W →L[ℝ] W →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ L).comp (A.comp L)

@[simp] theorem pullBilinear_apply (L : V →L[ℝ] W) (A : W →L[ℝ] W →L[ℝ] ℝ) (v w : V) :
    pullBilinear L A v w = A (L v) (L w) := rfl

theorem SameOrientation.pullback {A B : W →L[ℝ] W →L[ℝ] ℝ} (h : SameOrientation A B)
    (L : V →L[ℝ] W) : SameOrientation (pullBilinear L A) (pullBilinear L B) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨a, ha, ?_⟩
  ext v w
  rfl

theorem SameOrientation.symm {A B : V →L[ℝ] V →L[ℝ] ℝ} (h : SameOrientation A B) :
    SameOrientation B A := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  ext v w
  change B v w = a⁻¹ * (a * B v w)
  field_simp

theorem SameOrientation.trans {A B C : V →L[ℝ] V →L[ℝ] ℝ}
    (h : SameOrientation A B) (h' : SameOrientation B C) : SameOrientation A C := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  ext v w
  change a * (b * C v w) = a * b * C v w
  exact (mul_assoc _ _ _).symm

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- A skew area form on the product of two real lines changes sign
under reflection of the second coordinate. -/
theorem skewForm_neg_second (A : E₁ × E₁ →L[ℝ] E₁ × E₁ →L[ℝ] ℝ)
    (hA : ∀ v w, A v w = -A w v) (x y : E₁ × E₁) :
    A (x.1, -x.2) (y.1, -y.2) = -A x y := by
  have hd (v : E₁ × E₁) : A v v = 0 := by linarith [hA v v]
  let e : E₁ := EuclideanSpace.single 0 1
  have hcoord (u : E₁) : u 0 • e = u := by
    ext i
    rw [Subsingleton.elim i 0]
    simp [e, PiLp.smul_apply]
  have hhl (u v : E₁) : A (u, 0) (v, 0) = 0 := by
    have hu : (u, (0 : E₁)) = u 0 • (e, (0 : E₁)) := Prod.ext (hcoord u).symm (by simp)
    have hv : (v, (0 : E₁)) = v 0 • (e, (0 : E₁)) := Prod.ext (hcoord v).symm (by simp)
    rw [hu, hv]
    simp only [map_smul, smul_apply, smul_eq_mul, hd, mul_zero]
  have hvv (u v : E₁) : A (0, u) (0, v) = 0 := by
    have hu : ((0 : E₁), u) = u 0 • ((0 : E₁), e) := Prod.ext (by simp) (hcoord u).symm
    have hv : ((0 : E₁), v) = v 0 • ((0 : E₁), e) := Prod.ext (by simp) (hcoord v).symm
    rw [hu, hv]
    simp only [map_smul, smul_apply, smul_eq_mul, hd, mul_zero]
  have hexp (u v : E₁ × E₁) : A u v = A (u.1, 0) (0, v.2) + A (0, u.2) (v.1, 0) := by
    have hu : (u.1, (0 : E₁)) + ((0 : E₁), u.2) = u := Prod.ext (add_zero _) (zero_add _)
    have hv : (v.1, (0 : E₁)) + ((0 : E₁), v.2) = v := Prod.ext (add_zero _) (zero_add _)
    calc
      A u v = A ((u.1, 0) + (0, u.2)) ((v.1, 0) + (0, v.2)) := by rw [hu, hv]
      _ = _ := by
        simp only [map_add, add_apply, hhl, hvv, zero_add, add_zero]
        exact add_comm _ _
  rw [hexp (x.1, -x.2) (y.1, -y.2), hexp x y]
  have ha : ((0 : E₁), -y.2) = -((0 : E₁), y.2) := Prod.ext ((neg_zero : -(0 : E₁) = 0).symm) rfl
  have hb : ((0 : E₁), -x.2) = -((0 : E₁), x.2) := Prod.ext ((neg_zero : -(0 : E₁) = 0).symm) rfl
  change A (x.1, 0) (0, -y.2) + A (0, -x.2) (y.1, 0) = _
  simp only [ha, hb, map_neg, neg_apply, neg_add]

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.skewForm_neg_second
