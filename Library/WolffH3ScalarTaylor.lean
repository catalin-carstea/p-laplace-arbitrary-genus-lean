module

public import Proof.WolffNonlinearRemainder
import Proof.ParametricIntegration
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

public section

noncomputable section

open Set Filter
open scoped BigOperators ContDiff Interval InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

private theorem expand_bilinear_basis (b : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    B u v = ∑ i, ∑ j, B (b i) (b j) * b.repr u i * b.repr v j := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, sum_apply, map_smul, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def taylorHessianTerm (J : E → ℝ) (x y : E) (θ : Bool) :
    ((E × E × E) × ℝ) × ℝ → ℝ :=
  fun r =>
    let q := r.1.1
    let t := r.1.2
    let s := r.2
    (if θ then t else 1 - t) *
      fderiv ℝ (fderiv ℝ J) (q.1 + s • (q.2.2 + t • (q.2.1 - q.2.2))) x y

private theorem contDiff_taylorHessianTerm (J : E → ℝ) (hJ : ContDiff ℝ ∞ J)
    (x y : E) (θ : Bool) : ContDiff ℝ ∞ (taylorHessianTerm J x y θ) := by
  let q : (((E × E × E) × ℝ) × ℝ) → E × E × E := fun r => r.1.1
  let t : (((E × E × E) × ℝ) × ℝ) → ℝ := fun r => r.1.2
  let s : (((E × E × E) × ℝ) × ℝ) → ℝ := Prod.snd
  have hq : ContDiff ℝ ∞ q := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ t := contDiff_snd.comp contDiff_fst
  have hs : ContDiff ℝ ∞ s := contDiff_snd
  have hA := contDiff_fst.comp hq
  have hZ := contDiff_fst.comp (contDiff_snd.comp hq)
  have hW := contDiff_snd.comp (contDiff_snd.comp hq)
  have hpath := hA.add (hs.smul (hW.add (ht.smul (hZ.sub hW))))
  have hD := (hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
    (m := (⊤ : ℕ∞)) (by simp)
  have hH := ((hD.comp hpath).clm_apply (contDiff_const (c := x))).clm_apply
    (contDiff_const (c := y))
  cases θ
  · exact (contDiff_const.sub ht).mul hH
  · exact ht.mul hH

/-- Scalar Hessian coefficients for the double-segment flux remainder.
The Boolean index selects the two endpoint weights in the segment. -/
def doubleSegmentHessianCoefficient (J : E → ℝ) (x y : E) (θ : Bool)
    (q : E × E × E) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, taylorHessianTerm J x y θ ((q,t),s)

theorem contDiff_doubleSegmentHessianCoefficient (J : E → ℝ)
    (hJ : ContDiff ℝ ∞ J) (x y : E) (θ : Bool) :
    ContDiff ℝ ∞ (doubleSegmentHessianCoefficient J x y θ) :=
  contDiff_unit_interval_integral _ <|
    contDiff_unit_interval_integral _ (contDiff_taylorHessianTerm J hJ x y θ)

private theorem continuous_inner_taylorHessianTerm (J : E → ℝ)
    (hJ : ContDiff ℝ ∞ J) (x y : E) (θ : Bool) (q : E × E × E) :
    Continuous (fun t => ∫ s in (0 : ℝ)..1, taylorHessianTerm J x y θ ((q,t),s)) :=
  (contDiff_unit_interval_integral _ (contDiff_taylorHessianTerm J hJ x y θ)).continuous.comp
    (continuous_const.prodMk continuous_id)

/-- An expansion of the exact double-segment identity, with the two displacement
coordinates factored outside the Hessian coefficient. -/
theorem scalar_remainder_difference_eq_coefficients (J : E → ℝ)
    (hJ : ContDiff ℝ ∞ J) (b : OrthonormalBasis ι ℝ E) (a z w : E) :
    nonlinearRemainder J a z - nonlinearRemainder J a w =
      ∑ θ : Bool, ∑ i, ∑ j,
        doubleSegmentHessianCoefficient J (b i) (b j) θ (a,z,w) *
          b.repr (if θ then z else w) i * b.repr (z - w) j := by
  classical
  let G (θ : Bool) (i j : ι) (t s : ℝ) :=
    taylorHessianTerm J (b i) (b j) θ (((a,z,w),t),s) *
      b.repr (if θ then z else w) i * b.repr (z - w) j
  have hG (θ : Bool) (i j : ι) (t : ℝ) : Continuous (G θ i j t) := by
    dsimp [G]
    exact (((contDiff_taylorHessianTerm J hJ (b i) (b j) θ).continuous.comp
      (continuous_const.prodMk continuous_id)).mul continuous_const).mul continuous_const
  have hI (θ : Bool) (i j : ι) :
      Continuous (fun t => ∫ s in (0 : ℝ)..1, G θ i j t s) := by
    simp only [G, intervalIntegral.integral_mul_const]
    exact ((continuous_inner_taylorHessianTerm J hJ (b i) (b j) θ (a,z,w)).mul
      continuous_const).mul continuous_const
  have hpoint (t s : ℝ) :
      fderiv ℝ (fderiv ℝ J) (a + s • (w + t • (z - w))) (w + t • (z - w)) (z - w) =
        ∑ θ : Bool, ∑ i, ∑ j, G θ i j t s := by
    let H := fderiv ℝ (fderiv ℝ J) (a + s • (w + t • (z - w)))
    have hlin : w + t • (z - w) = t • z + (1 - t) • w := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    change H (w + t • (z - w)) (z - w) = _
    rw [hlin, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [expand_bilinear_basis b H z, expand_bilinear_basis b H w]
    simp only [G, taylorHessianTerm, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, H,
      Finset.mul_sum]
    congr 1 <;>
      apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> ring
  rw [nonlinearRemainder_sub_eq_double_integral J isOpen_univ
    (hJ.of_le (by simp)).contDiffOn a z w (fun _ _ _ _ => mem_univ _)]
  have hinner (t : ℝ) :
      (∫ s in (0 : ℝ)..1, ∑ θ : Bool, ∑ i, ∑ j, G θ i j t s) =
        ∑ θ : Bool, ∑ i, ∑ j, ∫ s in (0 : ℝ)..1, G θ i j t s := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro θ _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        exact intervalIntegral.integral_finsetSum (fun j _ => (hG θ i j t).intervalIntegrable _ _)
      · exact fun i _ => (continuous_finsetSum _ fun j _ => hG θ i j t).intervalIntegrable _ _
    · exact fun θ _ => (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => hG θ i j t).intervalIntegrable _ _
  simp_rw [hpoint, hinner]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro θ _
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hI θ i j).intervalIntegrable _ _)]
      simp only [G, intervalIntegral.integral_mul_const, doubleSegmentHessianCoefficient]
    · exact fun i _ => (continuous_finsetSum _ fun j _ => hI θ i j).intervalIntegrable _ _
  · exact fun θ _ => (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hI θ i j).intervalIntegrable _ _

#print axioms scalar_remainder_difference_eq_coefficients
#print axioms contDiff_doubleSegmentHessianCoefficient
end PLaplaceGenus.Wolff
