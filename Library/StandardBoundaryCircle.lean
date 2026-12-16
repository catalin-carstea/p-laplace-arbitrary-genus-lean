import Proof.CircleWinding
noncomputable section
open Set Real
namespace PLaplaceGenus

def standardBoundaryCircle (t : ℝ) : Circle := Circle.exp ((2 * Real.pi) * t)

theorem standardBoundaryCircle_endpoints : standardBoundaryCircle 0 = standardBoundaryCircle 1 := by
  simp [standardBoundaryCircle, Circle.exp_two_pi]

theorem standardBoundaryCircle_injOn : InjOn standardBoundaryCircle (Ioo 0 1) := by
  intro x hx y hy heq
  have hpi : 0 < 2 * Real.pi := by positivity
  have hx' : (2 * Real.pi) * x ∈ Ioc (0 : ℝ) (2 * Real.pi) := by constructor <;> nlinarith [hx.1, hx.2]
  have hy' : (2 * Real.pi) * y ∈ Ioc (0 : ℝ) (2 * Real.pi) := by constructor <;> nlinarith [hy.1, hy.2]
  have h := (Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by simp)) hx' hy' heq
  nlinarith

theorem standardBoundaryCircle_image : standardBoundaryCircle '' Ioo 0 1 = ({1} : Set Circle)ᶜ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hz
    have ht' : (2 * Real.pi) * t ∈ Ioc (0 : ℝ) (2 * Real.pi) := by constructor <;> nlinarith [ht.1, ht.2]
    have h2 : (2 * Real.pi) ∈ Ioc (0 : ℝ) (2 * Real.pi) := ⟨hpi, le_rfl⟩
    have he : Circle.exp ((2 * Real.pi) * t) = Circle.exp (2 * Real.pi) := by simpa [standardBoundaryCircle] using hz
    have hh := (Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by simp)) ht' h2 he
    nlinarith [ht.2]
  · intro hz
    have hs : Circle.exp '' Ioc (0 : ℝ) (2 * Real.pi) = Set.univ := by
      simpa only [zero_add, Circle.exp_surjective.range_eq] using Circle.periodic_exp.image_Ioc hpi 0
    have hzimg : z ∈ Circle.exp '' Ioc (0 : ℝ) (2 * Real.pi) := by rw [hs]; trivial
    obtain ⟨θ, hθ, hθz⟩ := hzimg
    have hθlt : θ < 2 * Real.pi := by
      refine lt_of_le_of_ne hθ.2 ?_
      intro heq
      have hz1 : z = 1 := by rw [← hθz, heq, Circle.exp_two_pi]
      exact hz (by simpa using hz1)
    refine ⟨θ / (2 * Real.pi), ⟨div_pos hθ.1 hpi, ?_⟩, ?_⟩
    · exact (div_lt_one hpi).2 hθlt
    · change Circle.exp ((2 * Real.pi) * (θ / (2 * Real.pi))) = z
      rw [mul_div_cancel₀ θ (ne_of_gt hpi), hθz]

#print axioms standardBoundaryCircle_injOn
#print axioms standardBoundaryCircle_image
end PLaplaceGenus
