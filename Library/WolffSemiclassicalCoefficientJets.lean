import WolffRescaledCoefficientJets

noncomputable section

set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set Function Metric TauCeti TauCeti.PDE
open scoped ContDiff NNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)

local instance : SeminormedAddCommGroup (G →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (G →L[ℝ] E) := inferInstance

private theorem norm_iteratedFDeriv_scaled_affine_on
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) {f : E → F} (hf : ContDiffOn ℝ ∞ f S)
    (q : E) (h : ℝ) (hh : 0 ≤ h) (a : ℝ) (ha : 0 ≤ a)
    (n : ℕ) {x : E} (hx : affineDilation q h x ∈ S) :
    ‖iteratedFDeriv ℝ n (fun y => a • f (affineDilation q h y)) x‖ =
      a * (h ^ n * ‖iteratedFDeriv ℝ n f (affineDilation q h x)‖) := by
  let T := affineDilation q h
  have hU : IsOpen (T ⁻¹' S) := hS.preimage (contDiff_affineDilation q h).continuous
  have hUdiff : ContDiffOn ℝ ∞ (f ∘ T) (T ⁻¹' S) :=
    hf.comp (contDiff_affineDilation q h).contDiffOn (mapsTo_preimage T S)
  have hLocal : ContDiffAt ℝ n (f ∘ T) x :=
    (hUdiff.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hmul := iteratedFDeriv_const_smul_apply' (a := a) hLocal
  change ‖iteratedFDeriv ℝ n (fun y => a • (f ∘ T) y) x‖ = _
  rw [hmul, norm_smul, Real.norm_of_nonneg ha,
    norm_iteratedFDeriv_comp_affineDilation_on hS hf q h hh n hx]

/-- The semiclassical derivative bounds for the physical coefficient fields
supply the rescaled local certificate. The physical drift and mass carry
one and two extra powers of h respectively. -/
theorem LocalRescaledDriftBounds.of_semiclassical_coefficients
    {S : Set E} (hS : IsOpen S) {R lo hi M M₀ M₁ : ℝ} (hR : 2 < R)
    (q : E) (h : ℝ) (hh : 0 < h) (hImage : MapsTo (affineDilation q h) (ball 0 R) S)
    {A : E → G →L[ℝ] E} {b : E → E} {c : E → ℝ}
    (hA : ContDiffOn ℝ ∞ A S) (hb : ContDiffOn ℝ ∞ b S) (hc : ContDiffOn ℝ ∞ c S)
    (hell : UniformlyEllipticOn S (fun x i j => transposeTestCoefficient A i j x) lo hi)
    (hA₀ : ∀ x ∈ S, ‖A x‖ ≤ M₀) (hA₁ : ∀ x ∈ S, h * ‖fderiv ℝ A x‖ ≤ M₁)
    (hAJ : ∀ i j (n : ℕ), n ≤ 3 → ∀ x ∈ S,
      h ^ n * ‖iteratedFDeriv ℝ n (transposeTestCoefficient A i j) x‖ ≤ M)
    (hbJ : ∀ i (n : ℕ), n ≤ 2 → ∀ x ∈ S,
      h ^ (n + 1) * ‖iteratedFDeriv ℝ n (fun y => b y i) x‖ ≤ M)
    (hcJ : ∀ (n : ℕ), n ≤ 2 → ∀ x ∈ S,
      h ^ (n + 2) * ‖iteratedFDeriv ℝ n c x‖ ≤ M) :
    let T := affineDilation q h
    LocalRescaledDriftBounds R lo hi M (3 * M) M M₀ M₁
      (A ∘ T) (fun y => h • b (T y)) (fun y => h ^ 2 * c (T y)) := by
  intro T
  have hT : ContDiff ℝ ∞ T := contDiff_affineDilation q h
  have hA' := hA.comp hT.contDiffOn hImage
  have hb' := (hb.comp hT.contDiffOn hImage).const_smul h
  have hc' := (hc.comp hT.contDiffOn hImage).const_smul (h ^ 2)
  have hEll' : UniformlyEllipticOn (ball (0 : E) R)
      (fun x i j => transposeTestCoefficient (A ∘ T) i j x) lo hi :=
    UniformlyEllipticOn.of_bounds hell.pos hell.le
      (fun _ hx => hell.lower_bound (hImage hx)) (fun _ hx => hell.upper_bound (hImage hx))
  have hAS (i j : Fin 2) : ContDiffOn ℝ ∞ (transposeTestCoefficient A i j) S := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj j
    change ContDiffOn ℝ ∞ (P ∘ fun y => A y (EuclideanSpace.proj i)) S
    exact P.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have hbS (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => b y i) S := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    change ContDiffOn ℝ ∞ (P ∘ b) S
    exact P.contDiff.comp_contDiffOn hb
  have h₂R : ball (0 : E) 2 ⊆ ball 0 R := ball_subset_ball hR.le
  refine LocalRescaledDriftBounds.of_iteratedFDeriv_bounds hR hA' hb' hc' hEll' ?_ ?_ ?_ ?_ ?_
  · exact fun x hx => hA₀ (T x) (hImage hx)
  · intro x hx
    have he := norm_iteratedFDeriv_comp_affineDilation_on hS hA q h hh.le 1 (hImage hx)
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, pow_one] at he
    exact he.le.trans (hA₁ (T x) (hImage hx))
  · intro i j n hn x hx
    change ‖iteratedFDeriv ℝ n ((transposeTestCoefficient A i j) ∘ T) x‖ ≤ M
    rw [norm_iteratedFDeriv_comp_affineDilation_on hS (hAS i j) q h hh.le n (hImage (h₂R hx))]
    exact hAJ i j n hn (T x) (hImage (h₂R hx))
  · intro i n hn x hx
    change ‖iteratedFDeriv ℝ n (fun y => h • (b (T y) i)) x‖ ≤ M
    rw [norm_iteratedFDeriv_scaled_affine_on hS (hbS i) q h hh.le h hh.le n (hImage (h₂R hx))]
    have he : h * (h ^ n * ‖iteratedFDeriv ℝ n (fun y => b y i) (T x)‖) =
        h ^ (n + 1) * ‖iteratedFDeriv ℝ n (fun y => b y i) (T x)‖ := by
      rw [pow_succ]
      ring
    exact he.le.trans (hbJ i n hn (T x) (hImage (h₂R hx)))
  · intro n hn x hx
    change ‖iteratedFDeriv ℝ n (fun y => h ^ 2 • c (T y)) x‖ ≤ M
    rw [norm_iteratedFDeriv_scaled_affine_on hS hc q h hh.le (h ^ 2) (sq_nonneg h)
      n (hImage (h₂R hx))]
    have he : h ^ 2 * (h ^ n * ‖iteratedFDeriv ℝ n c (T x)‖) =
        h ^ (n + 2) * ‖iteratedFDeriv ℝ n c (T x)‖ := by
      rw [pow_add]
      ring
    exact he.le.trans (hcJ n hn (T x) (hImage (h₂R hx)))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.LocalRescaledDriftBounds.of_semiclassical_coefficients
