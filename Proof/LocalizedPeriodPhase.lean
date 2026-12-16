import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

noncomputable section

open Set Filter
open scoped Topology

namespace PLaplaceGenus

/-- On a smaller exclusive arc, a continuous real phase aligns the
density to a chosen ray, while vanishing outside the original arc. -/
theorem exists_localized_period_phase
    {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (D : C(K, ℂ)) {U : Set K} (hU : IsOpen U) {x₀ : K} (hx : x₀ ∈ U)
    (hD : D x₀ ≠ 0) (β : ℝ) :
    ∃ (W : Set K) (θ : C(K, ℝ)), IsOpen W ∧ x₀ ∈ W ∧ closure W ⊆ U ∧
      EqOn θ 0 Uᶜ ∧
      ∀ x ∈ W, D x * Complex.exp ((θ x : ℂ) * Complex.I) =
        (‖D x‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
  let α := Complex.arg (D x₀)
  let u := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hu₀ : u ≠ 0 := Complex.exp_ne_zero _
  let F (x : K) := D x * u⁻¹
  have hF : Continuous F := D.continuous.mul continuous_const
  have hF₀ : F x₀ = ‖D x₀‖ := by
    change D x₀ * u⁻¹ = _
    calc
      _ = ((‖D x₀‖ : ℂ) * u) * u⁻¹ :=
        congrArg (· * u⁻¹) (Complex.norm_mul_exp_arg_mul_I (D x₀)).symm
      _ = _ := by simp [hu₀]
  have hV : IsOpen (U ∩ F ⁻¹' Complex.slitPlane) :=
    hU.inter (Complex.isOpen_slitPlane.preimage hF)
  have hxV : x₀ ∈ U ∩ F ⁻¹' Complex.slitPlane := by
    refine ⟨hx,?_⟩
    change F x₀ ∈ Complex.slitPlane
    rw [hF₀]
    exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr hD)
  obtain ⟨W,hW,hxW,hWV⟩ := isCompact_singleton.exists_isOpen_closure_subset
    (hV.mem_nhdsSet.mpr (singleton_subset_iff.mpr hxV))
  let φ : C(closure W, ℝ) := ⟨fun x => β - α - Complex.arg (F x),
    continuous_const.sub ((Complex.continuousOn_arg.comp hF.continuousOn
      (fun x hx' => (hWV hx').2)).domRestrict)⟩
  obtain ⟨g,hg⟩ := φ.exists_restrict_eq isClosed_closure
  obtain ⟨η,hη₀,hη₁,_⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    isClosed_closure (disjoint_left.mpr fun x hx' hxW' => hx' (hWV hxW').1)
  let θ := η * g
  refine ⟨W,θ,hW,hxW (mem_singleton x₀),hWV.trans inter_subset_left,?_,?_⟩
  · intro x hx'
    change η x * g x = 0
    rw [show η x = 0 from hη₀ hx', zero_mul]
  intro x hx'
  have hc : x ∈ closure W := subset_closure hx'
  have hθ : θ x = β - α - Complex.arg (F x) := by
    change η x * g x = _
    rw [show η x = 1 from hη₁ hc, one_mul]
    exact DFunLike.congr_fun hg ⟨x,hc⟩
  have hnorm : ‖F x‖ = ‖D x‖ := by simp [F, hu]
  have hd : D x = F x * u := by simp [F, hu₀]
  have he : Complex.exp ((α : ℂ) * Complex.I) *
      Complex.exp ((θ x : ℂ) * Complex.I) *
      Complex.exp ((Complex.arg (F x) : ℂ) * Complex.I) =
        Complex.exp ((β : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, hθ, Complex.ofReal_sub, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = (F x * u) * Complex.exp ((θ x : ℂ) * Complex.I) := by rw [← hd]
    _ = (‖D x‖ : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) *
        Complex.exp ((θ x : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg (F x) : ℂ) * Complex.I)) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (F x)]
      rw [hnorm]
      simp only [u]
      ring
    _ = _ := by rw [he]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_localized_period_phase
