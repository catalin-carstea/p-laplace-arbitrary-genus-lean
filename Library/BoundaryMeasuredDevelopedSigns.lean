import BoundaryDevelopedFaceNormalRead
import BoundaryMeasuredNoncritical

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "C" => euclideanTwoToComplex

/-- The measured pair in the physical face gives the admissibility,
relative tangential scale and sign in the continuous developed frame. -/
theorem boundaryMeasured_developed_sign_and_scale
    {G P : Mat₂} (hG : G.PosDef) (hP : 0 < P.det)
    {weight s ω : ℝ} (hWeight : 0 < weight) (hs : 0 < s) (hω : 0 < ω)
    (p : ℝ) (v : E) (T n F : ℂ)
    (hT : T = C ((-s) • WithLp.toLp 2 (P.col 1)))
    (hn : n = (-Complex.I * T) / (‖T‖ : ℂ))
    (hF : F = C (WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v)))
    {j d : ℝ}
    (hj : j = -s * (weight * fluxVector p G (WithLp.ofLp v) 0) / ω)
    (hd : d = -s * v 1 / ω) :
    let a := ⟪n,F⟫_ℝ
    let b := ⟪Complex.I * n,F⟫_ℝ
    ((j,d) ≠ (0,0) ↔ v ≠ 0) ∧
      (∃ m : ℝ, 0 < m ∧ d = m * b) ∧
      (v ≠ 0 → b ≠ 0 ∨ 0 < j * a) := by
  intro a b
  obtain ⟨ℓ,e,hℓ,_,hN,hB⟩ := exists_developedFaceFrame hP
  have hFrame := developedFaceFrame_read_normal hℓ hs e hN hB T hT
  have hN' : n = C (e 0) := hn.trans hFrame.1
  have hB' : Complex.I * n = C (e 1) := (congrArg (Complex.I * ·) hN').trans hFrame.2
  let w := WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v)
  have ha : a = ⟪e 0,w⟫_ℝ := by
    change ⟪n,F⟫_ℝ = _
    rw [hN',hF,euclideanTwoToComplex.inner_map_map]
  have hb : b = ⟪e 1,w⟫_ℝ := by
    change ⟪Complex.I * n,F⟫_ℝ = _
    rw [hB',hF,euclideanTwoToComplex.inner_map_map]
  let J : E := WithLp.toLp 2 (weight • fluxVector p G (WithLp.ofLp v))
  have hRead := boundaryMeasured_piola_frame_read hP e hℓ hN hB v J (speed := s) (ω := ω)
  refine ⟨boundaryMeasured_weightedPair_ne_zero_iff hG hWeight p v hs hω hj hd,
    ⟨s*ℓ/ω,div_pos (mul_pos hs hℓ) hω,hd.trans (hRead.2.trans (congrArg (s*ℓ/ω * ·) hb.symm))⟩,?_⟩
  intro hv
  rcases boundaryMeasured_piola_sign_of_weightedFlux hG hWeight hP p e hℓ hs hω hN hB hv hj hd with hd' | hj'
  · left
    intro hzero
    rw [← hb,hzero,mul_zero] at hd'
    exact (lt_irrefl 0) hd'
  · exact Or.inr (by simpa only [ha] using hj')

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryMeasured_developed_sign_and_scale
