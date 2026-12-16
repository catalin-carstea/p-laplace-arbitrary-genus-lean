import BoundaryMeasuredWeightedFlux

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- At a flat-face point the measured pair is nonzero exactly when the
actual covector is nonzero, for every positive boundary density. -/
theorem boundaryMeasured_weightedPair_ne_zero_iff
    {G : Mat₂} (hG : G.PosDef) {weight : ℝ} (hWeight : 0 < weight)
    (p : ℝ) (v : E) {speed density : ℝ} (hSpeed : 0 < speed) (hDensity : 0 < density)
    {j d : ℝ} (hj : j = -speed * (weight * fluxVector p G (WithLp.ofLp v) 0) / density)
    (hd : d = -speed * v 1 / density) :
    (j,d) ≠ (0,0) ↔ v ≠ 0 := by
  constructor
  · intro hjd hv
    apply hjd
    subst v
    rw [hj, hd]
    simp [fluxVector]
  · intro hv he
    let J : E := WithLp.toLp 2 (weight • fluxVector p G (WithLp.ofLp v))
    have hj₀ : -speed * WithLp.ofLp J 0 / density = 0 :=
      hj.symm.trans (congrArg Prod.fst he)
    have hd₀ : -speed * WithLp.ofLp v 1 / density = 0 :=
      hd.symm.trans (congrArg Prod.snd he)
    have hzero (x : ℝ) (h : -speed * x / density = 0) : x = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hDensity.ne')).resolve_left
        (neg_ne_zero.mpr hSpeed.ne')
    have hJ₀ := hzero _ hj₀
    have hv₁ := hzero _ hd₀
    have hpos := weighted_fluxVector_inner_pos hG hWeight p hv
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hpos
    change 0 < WithLp.ofLp J ⬝ᵥ WithLp.ofLp v at hpos
    simp [dotProduct, Fin.sum_univ_two, hJ₀, hv₁] at hpos

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryMeasured_weightedPair_ne_zero_iff
