import FlatBoundaryTaylorGlue
import FlatReflectionMoments
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set
open scoped BigOperators ContDiff Topology

namespace PLaplaceGenus

local notation "X" => ℝ × ℝ

private def normalScale (t : ℝ) : X →L[ℝ] X :=
  (t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem normalScale_apply (t : ℝ) (x : X) : normalScale t x = (t * x.1, x.2) :=
  rfl

private theorem uniqueDiffOn_closedRectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    UniqueDiffOn ℝ (Icc a b ×ˢ Icc c d) := by
  apply uniqueDiffOn_convex ((convex_Icc _ _).prod (convex_Icc _ _))
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  exact (nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hcd)

/-- A one-sided finite-order smooth field extends across the flat face of
a smaller rectangle. Each normal reflection is taken only at points
inside the original rectangle. -/
theorem exists_contDiffOn_flatReflectionExtension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) {n : ℕ} {f : X → F}
    (hf : ContDiffOn ℝ n f (Icc 0 R ×ˢ Icc (-R) R)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ g : X → F,
      ContDiffOn ℝ n g (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      EqOn g f (Icc 0 r ×ˢ Icc (-r) r) := by
  obtain ⟨w, hw⟩ := exists_flatReflection_weights n
  let t (i : Fin (n + 1)) : ℝ := -((i : ℕ) : ℝ) - 1
  let r : ℝ := R / (n + 1 : ℝ)
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hr : 0 < r := div_pos hR hn
  have hrR : r ≤ R := div_le_self hR.le (by linarith [show (0 : ℝ) ≤ n by positivity])
  let big : Set X := Icc 0 R ×ˢ Icc (-R) R
  let S : Set X := Icc (-r) r ×ˢ Icc (-r) r
  let ℓ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Spos := flatPositive ℓ S
  let Sneg := flatNegative ℓ S
  have hPos : Spos = Icc 0 r ×ˢ Icc (-r) r := by
    ext x
    change ((-r ≤ x.1 ∧ x.1 ≤ r) ∧ (-r ≤ x.2 ∧ x.2 ≤ r)) ∧ 0 ≤ x.1 ↔
      (0 ≤ x.1 ∧ x.1 ≤ r) ∧ (-r ≤ x.2 ∧ x.2 ≤ r)
    constructor
    · rintro ⟨⟨⟨_, h₁⟩, h₂⟩, h₀⟩
      exact ⟨⟨h₀, h₁⟩, h₂⟩
    · rintro ⟨⟨h₀, h₁⟩, h₂⟩
      exact ⟨⟨⟨(neg_nonpos.mpr hr.le).trans h₀, h₁⟩, h₂⟩, h₀⟩
  have hNeg : Sneg = Icc (-r) 0 ×ˢ Icc (-r) r := by
    ext x
    change ((-r ≤ x.1 ∧ x.1 ≤ r) ∧ (-r ≤ x.2 ∧ x.2 ≤ r)) ∧ x.1 ≤ 0 ↔
      (-r ≤ x.1 ∧ x.1 ≤ 0) ∧ (-r ≤ x.2 ∧ x.2 ≤ r)
    constructor
    · rintro ⟨⟨⟨h₁, _⟩, h₂⟩, h₀⟩
      exact ⟨⟨h₁, h₀⟩, h₂⟩
    · rintro ⟨⟨h₁, h₀⟩, h₂⟩
      exact ⟨⟨⟨h₁, h₀.trans hr.le⟩, h₂⟩, h₀⟩
  have hsub : Spos ⊆ big := by
    rw [hPos]
    exact prod_mono (Icc_subset_Icc_right hrR) (Icc_subset_Icc (by linarith) hrR)
  have hbU : UniqueDiffOn ℝ big := uniqueDiffOn_closedRectangle hR (by linarith)
  have hnU : UniqueDiffOn ℝ Sneg := by
    rw [hNeg]
    exact uniqueDiffOn_closedRectangle (by linarith) (by linarith)
  have hmaps (i : Fin (n + 1)) : MapsTo (normalScale (t i)) Sneg big := by
    rw [hNeg]
    intro x hx
    have hx₁ : -r ≤ x.1 ∧ x.1 ≤ 0 := hx.1
    have hx₂ : -r ≤ x.2 ∧ x.2 ≤ r := hx.2
    have ht₁ : t i ≤ 0 := by
      dsimp [t]
      linarith [show (0 : ℝ) ≤ ((i : ℕ) : ℝ) by positivity]
    have ht₂ : -(n + 1 : ℝ) ≤ t i := by
      have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
      have hi' : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
      dsimp [t]
      linarith
    rw [normalScale_apply]
    change (0 ≤ t i * x.1 ∧ t i * x.1 ≤ R) ∧ -R ≤ x.2 ∧ x.2 ≤ R
    refine ⟨⟨mul_nonneg_of_nonpos_of_nonpos ht₁ hx₁.2, ?_⟩,
      by linarith [hx₂.1], hx₂.2.trans hrR⟩
    calc
      t i * x.1 ≤ t i * (-r) := mul_le_mul_of_nonpos_left hx₁.1 ht₁
      _ ≤ -(n + 1 : ℝ) * (-r) := mul_le_mul_of_nonpos_right ht₂ (neg_nonpos.mpr hr.le)
      _ = R := by
        dsimp [r]
        field_simp
  let P := ftaylorSeriesWithin ℝ f big
  have hFb := hf.ftaylorSeriesWithin hbU
  let fNeg (x : X) := ∑ i, w i • f (normalScale (t i) x)
  let Q (i : Fin (n + 1)) (x : X) (m : ℕ) :=
    (P (normalScale (t i) x) m).compContinuousLinearMap (fun _ => normalScale (t i))
  have hQ (i : Fin (n + 1)) : HasFTaylorSeriesUpToOn n (f ∘ normalScale (t i)) (Q i) Sneg :=
    (hFb.compContinuousLinearMap (normalScale (t i))).mono (hmaps i)
  have hPlate (i : Fin (n + 1)) : ContDiffOn ℝ n (f ∘ normalScale (t i)) Sneg :=
    hf.comp (normalScale (t i)).contDiff.contDiffOn (hmaps i)
  have hNF : ContDiffOn ℝ n fNeg Sneg :=
    ContDiffOn.sum (fun i _ => (hPlate i).const_smul (w i))
  have hN := hNF.ftaylorSeriesWithin hnU
  have hMatch (x : X) (hx : x ∈ S) (h0 : ℓ x = 0) (m : ℕ) (hm : m ≤ n) :
      P x m = ftaylorSeriesWithin ℝ fNeg Sneg x m := by
    have hxN : x ∈ Sneg := ⟨hx, h0.le⟩
    have he (i : Fin (n + 1)) : normalScale (t i) x = x := by
      rw [normalScale_apply]
      change x.1 = 0 at h0
      exact Prod.ext (by simp [h0]) rfl
    have hDm (i : Fin (n + 1)) : ContDiffWithinAt ℝ m (f ∘ normalScale (t i)) Sneg x :=
      ((hPlate i).of_le (by exact_mod_cast hm)) x hxN
    have hSum : iteratedFDerivWithin ℝ m fNeg Sneg x = ∑ i,
        iteratedFDerivWithin ℝ m (w i • (f ∘ normalScale (t i))) Sneg x :=
      iteratedFDerivWithin_fun_sum_apply (u := Finset.univ)
        (f := fun i => w i • (f ∘ normalScale (t i))) hnU hxN
        (fun i _ => (hDm i).const_smul (w i))
    have hDer (i : Fin (n + 1)) :
        iteratedFDerivWithin ℝ m (w i • (f ∘ normalScale (t i))) Sneg x = w i • Q i x m := by
      rw [iteratedFDerivWithin_const_smul_apply (hDm i) hnU hxN]
      congr 1
      exact ((hQ i).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm) hnU hxN).symm
    change P x m = iteratedFDerivWithin ℝ m fNeg Sneg x
    rw [hSum]
    simp only [hDer]
    ext v
    simp only [sum_apply, smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Q, he]
    let a : Fin m → X := fun j => ((v j).1, 0)
    let b : Fin m → X := fun j => (0, (v j).2)
    have hv : a + b = v := by funext j; simp [a, b]
    have hnv (i : Fin (n + 1)) : (fun j => normalScale (t i) (v j)) = t i • a + b := by
      funext j
      simp [normalScale_apply, a, b, smul_eq_mul]
    simp_rw [hnv]
    exact ((sum_smul_multilinear_of_moments w t (fun k hk => hw k (hk.trans hm))
      (P x m) a b).trans (congrArg (P x m) hv)).symm
  let g (x : X) := if 0 ≤ ℓ x then f x else fNeg x
  have hg := contDiffOn_flatGlue_of_taylor ℓ (isClosed_Icc.prod isClosed_Icc)
    (hFb.mono hsub) hN hMatch
  have hi : interior S = Ioo (-r) r ×ˢ Ioo (-r) r := by
    simp only [S, interior_prod_eq, interior_Icc]
  refine ⟨r, hr, hrR, g, hi ▸ hg, ?_⟩
  intro x hx
  exact ite_eq_left hx.1.1

#print axioms exists_contDiffOn_flatReflectionExtension

end PLaplaceGenus
