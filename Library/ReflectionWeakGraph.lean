import ReflectionWeakTangential
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
open MeasureTheory Set TauCeti TopologicalSpace
open scoped Topology
namespace PLaplaceGenus

/-- The classical piecewise Hessian row of the 3,-2 reflected smooth function. -/
noncomputable def reflectedHessianRow (u : ℝ × ℝ → ℝ) (d : ℝ × ℝ)
    (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ({z : ℝ × ℝ | 0 < z.1}.piecewise
    (fderiv ℝ (directionalDeriv d u))
    (fderiv ℝ (directionalDeriv d (normalReflectedBranch u)))) z

/-- Every first derivative of the reflected smooth function has as its weak
Fréchet derivative the piecewise classical Hessian row. -/
theorem reflection_weak_hessian_row (u : ℝ × ℝ → ℝ) (d : ℝ × ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    HasWeakFDerivOn (volume : Measure (ℝ × ℝ)) ⊤
      (directionalDeriv d (normalReflection u)) (reflectedHessianRow u d) := by
  let S : Set (ℝ × ℝ) := {z | 0 < z.1}
  have hS : MeasurableSet S := isOpen_lt continuous_const continuous_fst |>.measurableSet
  have hb : ContDiff ℝ (⊤ : ℕ∞) (normalReflectedBranch u) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => 3 * u (normalScale ℝ (-1) z) - 2 * u (normalScale ℝ (-2) z))
    exact (contDiff_const.mul (hu.comp (normalScale ℝ (-1)).contDiff)).sub
      (contDiff_const.mul (hu.comp (normalScale ℝ (-2)).contDiff))
  have hc : ContDiff ℝ 1 (normalReflection u) := normalReflection_contDiff_one u hu
  have hd : Continuous (directionalDeriv d (normalReflection u)) := by
    have hh := (hc.fderiv_right (m := 0) (by simp)).continuous
    exact (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp hh
  have hl : LocallyIntegrable (directionalDeriv d (normalReflection u)) := hd.locallyIntegrable
  have hpiece (v : ℝ × ℝ) : LocallyIntegrable (fun x => reflectedHessianRow u d x v) := by
    have hf : Continuous (directionalDeriv v (directionalDeriv d u)) :=
      (directionalDeriv_smooth v _ (directionalDeriv_smooth d u hu)).continuous
    have hg : Continuous (directionalDeriv v (directionalDeriv d (normalReflectedBranch u))) :=
      (directionalDeriv_smooth v _ (directionalDeriv_smooth d _ hb)).continuous
    have ha := ((hf.locallyIntegrable (μ := volume)).indicator hS).add ((hg.locallyIntegrable (μ := volume)).indicator hS.compl)
    convert ha using 1
    funext x
    by_cases hx : x ∈ S <;> simp [reflectedHessianRow, S, hx, directionalDeriv]
  have hrow (v x : ℝ × ℝ) : reflectedHessianRow u d x v =
      S.piecewise (directionalDeriv v (directionalDeriv d u))
        (directionalDeriv v (directionalDeriv d (normalReflectedBranch u))) x := by
    by_cases hx : x ∈ S <;> simp [reflectedHessianRow, S, hx, directionalDeriv]
  have hn : HasWeakLineDerivOn volume ⊤ (directionalDeriv d (normalReflection u))
      (fun x => reflectedHessianRow u d x (1,0)) (1,0) := by
    apply (hasWeakLineDerivOn_iff (hl.locallyIntegrableOn _) ((hpiece (1,0)).locallyIntegrableOn _)).2
    intro φ hφ hφc _
    have h := normalReflection_weak_mixed_normal (ν := volume) u φ d hu hφ hφc
    have hnd (f : ℝ × ℝ → ℝ) : normalDeriv f = directionalDeriv (1,0) f := rfl
    simp_rw [hnd] at h
    have hline (x : ℝ × ℝ) : lineDeriv ℝ φ x (1,0) = fderiv ℝ φ x (1,0) :=
      (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [MeasureTheory.Measure.volume_eq_prod] 
    simpa [hline, hrow, S, normalDeriv, directionalDeriv, smul_eq_mul, mul_comm] using h
  have ht : HasWeakLineDerivOn volume ⊤ (directionalDeriv d (normalReflection u))
      (fun x => reflectedHessianRow u d x (0,1)) (0,1) := by
    apply (hasWeakLineDerivOn_iff (hl.locallyIntegrableOn _) ((hpiece (0,1)).locallyIntegrableOn _)).2
    intro φ hφ hφc _
    have h := normalReflection_weak_mixed_tangential (ν := volume) u φ d 1 hu hφ hφc
    have hline (x : ℝ × ℝ) : lineDeriv ℝ φ x (0,1) = fderiv ℝ φ x (0,1) :=
      (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [MeasureTheory.Measure.volume_eq_prod]
    simpa [hline, hrow, S, directionalDeriv, smul_eq_mul, mul_comm] using h
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := (hn.smul_direction v.1).add_direction (ht.smul_direction v.2)
  have hvdir : v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) = v := by
    ext <;> simp
  rw [hvdir] at hv
  convert hv using 1
  funext x
  have : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := hvdir.symm
  calc
    reflectedHessianRow u d x v = reflectedHessianRow u d x
        (v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ)) := congrArg _ this
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply]

/-- Transport the piecewise weak Hessian rows to Tau's normal-first Euclidean product. -/
theorem reflection_weak_hessian_row_withLp (u : ℝ × ℝ → ℝ) (d : ℝ × ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    HasWeakFDerivOn (volume : Measure (WithLp 2 (ℝ × ℝ))) ⊤
      (fun x => directionalDeriv d (normalReflection u) x.ofLp)
      (fun x => (reflectedHessianRow u d x.ofLp).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap) := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h := (reflection_weak_hessian_row u d hu).comp_continuousLinearEquiv (U := ⊤)
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)
    (WithLp.volume_preserving_ofLp ℝ ℝ) (fun _ _ => by simp)
  exact h

/-- The normal-first coordinate vector of the classical first derivatives. -/
noncomputable def reflectedGradient (u : ℝ × ℝ → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    WithLp 2 (ℝ × ℝ) := WithLp.toLp 2
      (directionalDeriv (1,0) (normalReflection u) x.ofLp,
       directionalDeriv (0,1) (normalReflection u) x.ofLp)

/-- The normal-first vector-valued Hessian, assembled from the two scalar rows. -/
noncomputable def reflectedHessian (u : ℝ × ℝ → ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    (((reflectedHessianRow u (1,0) x.ofLp).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).prod
      ((reflectedHessianRow u (0,1) x.ofLp).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap))

/-- The actual gradient-coordinate vector of the reflected function has the assembled
piecewise Hessian as weak Fréchet derivative on Tau's normal-first plane. -/
theorem reflection_weak_gradient_withLp (u : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    HasWeakFDerivOn (volume : Measure (WithLp 2 (ℝ × ℝ))) ⊤
      (reflectedGradient u) (reflectedHessian u) := by
  have h0 := reflection_weak_hessian_row_withLp u (1,0) hu
  have h1 := reflection_weak_hessian_row_withLp u (0,1) hu
  have hp := (h0.prodMk h1).clm_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
  exact hp

/-- The reflected value in the canonical normal-first coordinates. -/
noncomputable def reflectedValue (u : ℝ × ℝ → ℝ) (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  normalReflection u x.ofLp

/-- The actual reflected gradient vector is the weak first derivative of the
reflected value on the canonical plane. -/
theorem reflection_weak_value_withLp (u : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    HasWeakFDerivOn (volume : Measure (WithLp 2 (ℝ × ℝ))) ⊤
      (reflectedValue u) (fun x => innerSL ℝ (reflectedGradient u x)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hF : ContDiff ℝ 1 (reflectedValue u) :=
    (normalReflection_contDiff_one u hu).comp e.contDiff
  have hw := hF.contDiffOn.hasWeakFDerivOn_fderiv
    (μ := (volume : Measure (WithLp 2 (ℝ × ℝ)))) (Ω := ⊤)
  have hEq (x : WithLp 2 (ℝ × ℝ)) : fderiv ℝ (reflectedValue u) x =
      innerSL ℝ (reflectedGradient u x) := by
    ext v
    have hd : DifferentiableAt ℝ (normalReflection u) x.ofLp :=
      ((normalReflection_contDiff_one u hu).differentiable (by simp)) _
    have hcomp : fderiv ℝ (reflectedValue u) x v =
        fderiv ℝ (normalReflection u) x.ofLp v.ofLp := by
      change fderiv ℝ (normalReflection u ∘ e) x v = _
      have hchain := fderiv_comp (f := (e : WithLp 2 (ℝ × ℝ) → ℝ × ℝ))
        (g := normalReflection u) x hd e.differentiableAt
      rw [e.fderiv] at hchain
      exact congrFun (congrArg DFunLike.coe hchain) v
    rw [hcomp]
    have hv : v.ofLp = v.ofLp.1 • ((1,0) : ℝ × ℝ) + v.ofLp.2 • ((0,1) : ℝ × ℝ) := by
      ext <;> simp
    calc
      fderiv ℝ (normalReflection u) x.ofLp v.ofLp =
          fderiv ℝ (normalReflection u) x.ofLp
            (v.ofLp.1 • ((1,0) : ℝ × ℝ) + v.ofLp.2 • ((0,1) : ℝ × ℝ)) := congrArg _ hv
      _ = innerSL ℝ (reflectedGradient u x) v := by
        rw [map_add, map_smul, map_smul]
        simp [reflectedGradient, directionalDeriv, WithLp.prod_inner_apply]
  rw [show fderiv ℝ (reflectedValue u) = fun x => innerSL ℝ (reflectedGradient u x) from funext hEq] at hw
  exact hw

#print axioms reflection_weak_value_withLp
#print axioms reflection_weak_gradient_withLp
#print axioms reflection_weak_hessian_row_withLp
#print axioms reflection_weak_hessian_row
end PLaplaceGenus
