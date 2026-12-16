import WolffModulatedPhysicalRead
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section

open Filter Function Set
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M H Q P : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {I : ModelWithCorners ℝ Q H} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Evaluate the two wavelength parameters on the diagonal and take
the fast phase from the single original developing map. -/
def ambientApproximateProfile (h : ℝ) (κ : M → E) (a : M → P)
    (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (x : M) : ℝ :=
  Real.exp (κ x 0 / h) * V (h,h,a x,κ x 1 / h)

theorem contMDiff_ambientApproximateProfile (h : ℝ) (κ : M → E) (a : M → P)
    (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (hκ : ContMDiff I IE ∞ κ)
    (ha : ContMDiff I 𝓘(ℝ, P) ∞ a) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContMDiff I IR ∞ (ambientApproximateProfile h κ a V) := by
  let X (i : Fin 2) := (h⁻¹ : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i
  have hX (i : Fin 2) : ContMDiff I IR ∞ (X i ∘ κ) := (X i).contMDiff.comp hκ
  have hArgs : ContMDiff I 𝓘(ℝ, ℝ × (ℝ × (P × ℝ))) ∞
      (fun x => (h,h,a x,X 1 (κ x))) :=
    contMDiff_const.prodMk_space (contMDiff_const.prodMk_space (ha.prodMk_space (hX 1)))
  let mul : ℝ × ℝ → ℝ := fun z => z.1 * z.2
  have hmul : ContDiff ℝ (⊤ : ℕ∞) mul := contDiff_fst.mul contDiff_snd
  have hExp : ContMDiff I IR ∞ (Real.exp ∘ X 0 ∘ κ) := Real.contDiff_exp.contMDiff.comp (hX 0)
  have hComp := hmul.contMDiff.comp (hExp.prodMk_space (hV.contMDiff.comp hArgs))
  change ContMDiff I IR ∞
    (fun x => Real.exp (κ x 0 / h) * V (h,h,a x,κ x 1 / h))
  simp only [div_eq_inv_mul]
  exact hComp

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The same ambient scalar has the local approximate-profile germ
after changing to an original inverse sheet and cutting off the profile. -/
theorem ambientApproximateProfile_eq_local {h : ℝ} (κ : M → E) (a : M → P)
    (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (W : ℝ × (ℝ × (E × ℝ)) → ℝ)
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source) (hκ : Continuous κ)
    {x : M} (hx : x ∈ e.source)
    (hW : W =ᶠ[𝓝 (h,h,κ x,κ x 1 / h)]
      fun z => V (z.1,z.2.1,a (e.symm z.2.2.1),z.2.2.2)) :
    ambientApproximateProfile h κ a V =ᶠ[𝓝 x] wolffDevelopedProfileFunction h (W.curry h) ∘ κ := by
  let z (y : M) : ℝ × (ℝ × (E × ℝ)) := (h,h,κ y,κ y 1 / h)
  have hz : Tendsto z (𝓝 x) (𝓝 (h,h,κ x,κ x 1 / h)) :=
    (continuous_const.prodMk (continuous_const.prodMk
      (hκ.prodMk (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hκ).div_const h)))).continuousAt
  filter_upwards [hz.eventually hW,e.open_source.mem_nhds hx] with y hy hyE
  have hki : e.symm (κ y) = y := by rw [← he hyE,e.left_inv hyE]
  change W (h,h,κ y,κ y 1 / h) = V (h,h,a (e.symm (κ y)),κ y 1 / h) at hy
  rw [hki] at hy
  change Real.exp (κ y 0 / h) * V (h,h,a y,κ y 1 / h) =
    Real.exp (κ y 0 / h) * W (h,h,wolffDevelopedFastGraph h (κ y))
  rw [wolffDevelopedFastGraph_apply,hy]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contMDiff_ambientApproximateProfile
#print axioms PLaplaceGenus.Wolff.ambientApproximateProfile_eq_local
