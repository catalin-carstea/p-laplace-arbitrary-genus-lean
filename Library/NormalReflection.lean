import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

open Filter Set
open scoped Topology
namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two smooth branches with matching value and first jet across the flat
interface paste to a globally C¹ function. -/
theorem contDiff_one_paste_halfspace (f g : ℝ × E → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hv : ∀ x : E, f (0,x) = g (0,x))
    (hd : ∀ x : E, fderiv ℝ f (0,x) = fderiv ℝ g (0,x)) :
    ContDiff ℝ 1 ({z : ℝ × E | 0 ≤ z.1}.piecewise f g) := by
  classical
  let S : Set (ℝ × E) := {z | 0 ≤ z.1}
  let F := S.piecewise f g
  let D := S.piecewise (fderiv ℝ f) (fderiv ℝ g)
  have hfc : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := 0) (by simp)).continuous
  have hgc : Continuous (fderiv ℝ g) := (hg.fderiv_right (m := 0) (by simp)).continuous
  have hbound : ∀ z ∈ frontier S, z.1 = 0 := by
    intro z hz
    have hh := frontier_le_subset_eq continuous_const (continuous_fst : Continuous (fun z : ℝ × E => z.1)) hz
    exact hh.symm
  have hDc : Continuous D := by
    apply Continuous.piecewise _ hfc hgc
    intro z hz
    have hz0 := hbound z hz
    obtain ⟨t,x⟩ := z
    dsimp at hz0
    subst t
    exact hd x
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨D, hDc, fun z => ?_⟩
  by_cases hp : 0 < z.1
  · have hn : {y : ℝ × E | 0 < y.1} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_fst).mem_nhds hp
    have he : F =ᶠ[𝓝 z] f := by
      filter_upwards [hn] with y hy
      simp [F, S, le_of_lt hy]
    have hDz : D z = fderiv ℝ f z := by simp [D, S, le_of_lt hp]
    rw [hDz]
    exact ((hf.differentiable (by simp)) z).hasFDerivAt.congr_of_eventuallyEq he
  · by_cases hn : z.1 < 0
    · have hn' : {y : ℝ × E | y.1 < 0} ∈ 𝓝 z := (isOpen_lt continuous_fst continuous_const).mem_nhds hn
      have he : F =ᶠ[𝓝 z] g := by
        filter_upwards [hn'] with y hy
        simp [F, S, not_le_of_gt hy]
      have hDz : D z = fderiv ℝ g z := by simp [D, S, not_le_of_gt hn]
      rw [hDz]
      exact ((hg.differentiable (by simp)) z).hasFDerivAt.congr_of_eventuallyEq he
    · have hz : z.1 = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      obtain ⟨t,x⟩ := z
      dsimp at hz
      subst t
      have hDz : D (0,x) = fderiv ℝ f (0,x) := by simp [D, S]
      rw [hDz]
      apply hasFDerivWithinAt_univ.mp
      have hf' : HasFDerivWithinAt F (fderiv ℝ f (0,x)) S (0,x) :=
        (((hf.differentiable (by simp)) (0,x)).hasFDerivAt.hasFDerivWithinAt).congr
          (by intro y hy; simp [F, S, hy]) (by simp [F, S])
      have hg' : HasFDerivWithinAt F (fderiv ℝ f (0,x)) Sᶜ (0,x) := by
        rw [hd x]
        apply (((hg.differentiable (by simp)) (0,x)).hasFDerivAt.hasFDerivWithinAt).congr
        · intro y hy
          have hy' : y ∉ S := hy
          exact Set.piecewise_eq_of_notMem S f g hy'
        · simp [F, S, hv x]
      simpa only [union_compl_self] using hf'.union hg'

/-- Linear scaling in the normal coordinate, leaving tangential coordinates fixed. -/
noncomputable def normalScale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (k • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

/-- The reflected branch in the normal coordinate. -/
noncomputable def normalReflectedBranch (u : ℝ × E → ℝ) : ℝ × E → ℝ :=
  fun z => 3 * u (normalScale E (-1) z) - 2 * u (normalScale E (-2) z)

/-- First-order matching of the exact 3,-2 normal-reflection formula. -/
theorem normalReflectedBranch_first_jet (u : ℝ × E → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : E) :
    u (0,x) = normalReflectedBranch u (0,x) ∧
    fderiv ℝ u (0,x) = fderiv ℝ (normalReflectedBranch u) (0,x) := by
  have hscale (k : ℝ) : normalScale E k (0,x) = (0,x) := by simp [normalScale]
  have hu' : HasFDerivAt u (fderiv ℝ u (0,x)) (0,x) := ((hu.differentiable (by simp)) (0,x)).hasFDerivAt
  have hu₁ : HasFDerivAt u (fderiv ℝ u (0,x)) (normalScale E (-1) (0,x)) := by simpa only [hscale] using hu'
  have hu₂ : HasFDerivAt u (fderiv ℝ u (0,x)) (normalScale E (-2) (0,x)) := by simpa only [hscale] using hu'
  have h₁ := hu₁.comp (0,x) ((normalScale E (-1)).hasFDerivAt)
  have h₂ := hu₂.comp (0,x) ((normalScale E (-2)).hasFDerivAt)
  have hb : HasFDerivAt (normalReflectedBranch u)
      ((3 : ℝ) • ((fderiv ℝ u (0,x)).comp (normalScale E (-1))) -
       (2 : ℝ) • ((fderiv ℝ u (0,x)).comp (normalScale E (-2)))) (0,x) := by
    exact (h₁.const_smul (3 : ℝ)).sub (h₂.const_smul (2 : ℝ))
  constructor
  · dsimp [normalReflectedBranch]
    rw [hscale, hscale]
    ring
  · rw [hb.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    have he : (3 : ℝ) • (normalScale E (-1) z) - (2 : ℝ) • (normalScale E (-2) z) = z := by
      obtain ⟨t,y⟩ := z
      apply Prod.ext
      · simp [normalScale]
        ring
      · simp [normalScale]
        module
    have hmap := congrArg (fderiv ℝ u (0,x)) he
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul] at hmap ⊢
    linarith

/-- The actual 3,-2 normal reflection agrees with u for t≥0 and is globally C¹. -/
noncomputable def normalReflection (u : ℝ × E → ℝ) : ℝ × E → ℝ :=
  {z : ℝ × E | 0 ≤ z.1}.piecewise u (normalReflectedBranch u)

theorem normalReflection_contDiff_one (u : ℝ × E → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ 1 (normalReflection u) := by
  have hbranch : ContDiff ℝ (⊤ : ℕ∞) (normalReflectedBranch u) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => 3 * u (normalScale E (-1) z) - 2 * u (normalScale E (-2) z))
    exact (contDiff_const.mul (hu.comp (normalScale E (-1)).contDiff)).sub
      (contDiff_const.mul (hu.comp (normalScale E (-2)).contDiff))
  exact contDiff_one_paste_halfspace u (normalReflectedBranch u) hu hbranch
    (fun x => (normalReflectedBranch_first_jet u hu x).1)
    (fun x => (normalReflectedBranch_first_jet u hu x).2)

/-- The full Fréchet derivative at the interface is the original first jet. -/
theorem normalReflection_fderiv_interface (u : ℝ × E → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : E) :
    fderiv ℝ (normalReflection u) (0,x) = fderiv ℝ u (0,x) := by
  classical
  let S : Set (ℝ × E) := {z | 0 ≤ z.1}
  let v := normalReflectedBranch u
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => 3 * u (normalScale E (-1) z) - 2 * u (normalScale E (-2) z))
    exact (contDiff_const.mul (hu.comp (normalScale E (-1)).contDiff)).sub
      (contDiff_const.mul (hu.comp (normalScale E (-2)).contDiff))
  obtain ⟨hvalue, hjet⟩ := normalReflectedBranch_first_jet u hu x
  have h1 : HasFDerivWithinAt (normalReflection u) (fderiv ℝ u (0,x)) S (0,x) :=
    (((hu.differentiable (by simp)) (0,x)).hasFDerivAt.hasFDerivWithinAt).congr
      (by intro y hy; exact Set.piecewise_eq_of_mem S u v hy) (by simp [normalReflection])
  have h2 : HasFDerivWithinAt (normalReflection u) (fderiv ℝ u (0,x)) Sᶜ (0,x) := by
    rw [hjet]
    apply (((hv.differentiable (by simp)) (0,x)).hasFDerivAt.hasFDerivWithinAt).congr
    · intro y hy
      exact Set.piecewise_eq_of_notMem S u v hy
    · simp [normalReflection, hvalue, v]
  have h := hasFDerivWithinAt_univ.mp (by simpa only [union_compl_self] using h1.union h2)
  exact h.fderiv

#print axioms normalReflection_fderiv_interface
/-- The reflected function agrees locally with the original function in the
positive half-space and with the explicit reflected branch in the negative half-space. -/
theorem normalReflection_eventually_branches (u : ℝ × E → ℝ) (z : ℝ × E) :
    (0 < z.1 → normalReflection u =ᶠ[𝓝 z] u) ∧
    (z.1 < 0 → normalReflection u =ᶠ[𝓝 z] normalReflectedBranch u) := by
  constructor
  · intro hz
    have hn : {y : ℝ × E | 0 < y.1} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_fst).mem_nhds hz
    filter_upwards [hn] with y hy
    simp [normalReflection, le_of_lt hy]
  · intro hz
    have hn : {y : ℝ × E | y.1 < 0} ∈ 𝓝 z := (isOpen_lt continuous_fst continuous_const).mem_nhds hz
    filter_upwards [hn] with y hy
    simp [normalReflection, not_le_of_gt hy]

/-- The first and second classical Fréchet derivatives are exactly the
corresponding branch derivatives away from the interface. -/
theorem normalReflection_classical_derivatives_off_interface (u : ℝ × E → ℝ) (z : ℝ × E) :
    (0 < z.1 → fderiv ℝ (normalReflection u) z = fderiv ℝ u z ∧
      fderiv ℝ (fderiv ℝ (normalReflection u)) z = fderiv ℝ (fderiv ℝ u) z) ∧
    (z.1 < 0 → fderiv ℝ (normalReflection u) z = fderiv ℝ (normalReflectedBranch u) z ∧
      fderiv ℝ (fderiv ℝ (normalReflection u)) z = fderiv ℝ (fderiv ℝ (normalReflectedBranch u)) z) := by
  obtain ⟨hp, hn⟩ := normalReflection_eventually_branches u z
  exact ⟨fun hz => ⟨(hp hz).fderiv_eq, (hp hz).fderiv.fderiv_eq⟩,
    fun hz => ⟨(hn hz).fderiv_eq, (hn hz).fderiv.fderiv_eq⟩⟩

#print axioms normalReflection_classical_derivatives_off_interface
#print axioms normalReflection_eventually_branches
#print axioms normalReflection_contDiff_one
#print axioms normalReflectedBranch_first_jet
#print axioms contDiff_one_paste_halfspace
end PLaplaceGenus
