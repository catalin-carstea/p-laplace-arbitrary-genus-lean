import BoundaryShearReflectedDistortion
import BoundaryDistortionWirtinger
import BeltramiDistortion

open Complex

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)

/-- The Wirtinger pair for the conjugated natural field, expressed directly
from the ordinary weak gradients of the two real-valued components. -/
def boundaryNaturalWirtinger (A B : F) : ℂ × ℂ :=
  let x := Complex.mk A.fst (-B.fst)
  let y := Complex.mk A.snd (-B.snd)
  ((x - I * y) / 2, (x + I * y) / 2)

theorem boundaryNaturalWirtinger_energy (A B : F) :
    2 * (‖(boundaryNaturalWirtinger A B).1‖ ^ 2 + ‖(boundaryNaturalWirtinger A B).2‖ ^ 2) =
      A.fst ^ 2 + A.snd ^ 2 + B.fst ^ 2 + B.snd ^ 2 := by
  simp only [boundaryNaturalWirtinger, Complex.sq_norm]
  rw [Complex.normSq_div, Complex.normSq_div]
  simp only [Complex.normSq_ofNat, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub]
  ring

theorem boundaryNaturalWirtinger_jacobian (A B : F) :
    ‖(boundaryNaturalWirtinger A B).1‖ ^ 2 - ‖(boundaryNaturalWirtinger A B).2‖ ^ 2 =
      A.snd * B.fst - A.fst * B.snd := by
  simp only [boundaryNaturalWirtinger, Complex.sq_norm]
  rw [Complex.normSq_div, Complex.normSq_div]
  simp only [Complex.normSq_ofNat, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub]
  ring

/-- The reflected signed distortion inequality implies the inhomogeneous
Wirtinger bound used by the near-two continuity theorem. -/
theorem exists_boundaryNaturalDistortion_wirtinger_bound {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C) :
    ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧
      ∀ (a b : ℝ) (A B : F), boundaryNaturalDistortion K C a b A B →
        ‖(boundaryNaturalWirtinger A B).2‖ ≤
          k * ‖(boundaryNaturalWirtinger A B).1‖ + d * (1 + ‖Complex.mk a (-b)‖) := by
  obtain ⟨k, d, hk, hk', hd, hI⟩ := exists_wirtinger_bound_of_inhomogeneous_distortion hK hC
  refine ⟨k, 2 * d, hk, hk', by positivity, ?_⟩
  intro a b A B h
  let X := (boundaryNaturalWirtinger A B).1
  let Y := (boundaryNaturalWirtinger A B).2
  unfold boundaryNaturalDistortion at h
  rw [← boundaryNaturalWirtinger_energy, ← boundaryNaturalWirtinger_jacobian] at h
  have ha : |a| ≤ ‖Complex.mk a (-b)‖ := Complex.abs_re_le_norm _
  have hb : |b| ≤ ‖Complex.mk a (-b)‖ := by
    have h := Complex.abs_im_le_norm (Complex.mk a (-b))
    change |-b| ≤ ‖Complex.mk a (-b)‖ at h
    simpa only [abs_neg] using h
  have hR : 1 + |a| + |b| ≤ 2 * (1 + ‖Complex.mk a (-b)‖) := by linarith
  have hEnergy : ‖X‖ ^ 2 + ‖Y‖ ^ 2 ≤ K * (‖X‖ ^ 2 - ‖Y‖ ^ 2) + C * (1 + |a| + |b|) ^ 2 := by
    change 2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) ≤ _ at h
    linarith only [h, sq_nonneg ‖X‖, sq_nonneg ‖Y‖]
  have hXY := hI ‖X‖ ‖Y‖ (1 + |a| + |b|) (norm_nonneg _) (norm_nonneg _) (by positivity) hEnergy
  calc
    _ ≤ k * ‖X‖ + d * (1 + |a| + |b|) := hXY
    _ ≤ k * ‖X‖ + d * (2 * (1 + ‖Complex.mk a (-b)‖)) := by gcongr
    _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryNaturalDistortion_wirtinger_bound
