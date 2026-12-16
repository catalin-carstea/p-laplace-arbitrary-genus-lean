import WolffC4DirectionalAssembly
import WolffFiniteLinearSchauderGain

noncomputable section

set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti TauCeti.PDE Matrix Metric
open scoped ContDiff Topology Distributions Gradient InnerProductSpace ENNReal NNReal

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "I₂" => Fin 2 × Fin 2

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Principal coefficient of the differentiated flux. -/
def quasilinearPrincipal (F : X × Plane → Plane) (z : X × Plane) :
    Plane →L[ℝ] Plane :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ X Plane)

/-- Smooth data in the twice differentiated flux equation. The
background derivatives are stored through order two and the gradient is
stored without differentiating it. -/
abbrev SecondFluxLowerData (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (X × Plane) × ((Plane →L[ℝ] X) × (I₂ → X))

def secondFluxLowerRead (a : Plane → X) (u : Plane → ℝ) (x : Plane) :
    SecondFluxLowerData X :=
  ((a x, ∇ u x),
    (fderiv ℝ a x, fun i => fderiv ℝ (fun y => fderiv ℝ a y (b i.1)) x (b i.2)))

/-- Smooth lower-order source in the exact twice differentiated
quasilinear equation. Its only highest potential reads are the four
second directional derivatives. -/
def secondFluxStructuredSource (F : X × Plane → Plane) (i : I₂)
    (z : SecondFluxLowerData X × (I₂ → ℝ)) : Plane :=
  let a := z.1
  let v := z.2
  let dz (j : Fin 2) : X × Plane := (a.2.1 (b j), ∑ k : Fin 2, v (j, k) • b k)
  Neg.neg ((fderiv ℝ F a.1) (a.2.2 i, 0) +
    (fderiv ℝ (fderiv ℝ F) a.1 (dz i.2)) (dz i.1))

/-- The second directional derivative of the literal nonlinear flux is
the principal coefficient on the gradient of the second directional
potential plus its exact lower-order source. -/
theorem quasilinear_secondDirectional_chain
    {W : Opens Plane} {a : Plane → X} (ha : ContDiffOn ℝ 4 a W)
    {u : Plane → ℝ} (hu : ContDiffOn ℝ 3 u W)
    {F : X × Plane → Plane} {S : Set (X × Plane)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ 3 F S)
    (hMaps : MapsTo (fun x => (a x, ∇ u x)) W S)
    (i : I₂) {x : Plane} (hx : x ∈ W) :
    let v (k : I₂) (y : Plane) := fderiv ℝ (fun z => fderiv ℝ u z (b k.1)) y (b k.2)
    chartFluxDirectionalDerivatives [b i.1, b i.2] (fun y => F (a y, ∇ u y)) x =
      quasilinearPrincipal F (a x, ∇ u x) (∇ (v i) x) -
        secondFluxStructuredSource F i (secondFluxLowerRead a u x, fun k => v k x) := by
  dsimp only
  let v (i : I₂) (y : Plane) := fderiv ℝ (fun z => fderiv ℝ u z (b i.1)) y (b i.2)
  let Z (y : Plane) := (a y, ∇ u y)
  let J := F ∘ Z
  let Dz (j : Fin 2) (y : Plane) := (fderiv ℝ a y (b j), fderiv ℝ (∇ u) y (b j))
  have hGrad₂ : ContDiffOn ℝ 2 (∇ u) W :=
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen W.isOpen (by norm_num))
  have hZ : ContDiffOn ℝ 2 Z W := (ha.of_le (by norm_num)).prodMk hGrad₂
  have hDz (j : Fin 2) : ContDiffOn ℝ 1 (Dz j) W :=
    (((ha.fderiv_of_isOpen W.isOpen (by norm_num)) : ContDiffOn ℝ 3 (fderiv ℝ a) W).of_le
      (by norm_num)).clm_apply contDiffOn_const |>.prodMk
        ((hGrad₂.fderiv_of_isOpen W.isOpen (by norm_num)).clm_apply contDiffOn_const)
  have hCoeff₁ : ContDiffOn ℝ 2 (fderiv ℝ F ∘ Z) W :=
    (hF.fderiv_of_isOpen hS (by norm_num)).comp hZ hMaps
  have hFirst (j : Fin 2) (y : Plane) (hy : y ∈ W) :
      fderiv ℝ J y (b j) = fderiv ℝ F (Z y) (Dz j y) := by
    have hFD := (((hF _ (hMaps hy)).contDiffAt (hS.mem_nhds (hMaps hy))).differentiableAt (by norm_num))
    have hZa := (((ha _ hy).contDiffAt (W.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    have hZg := (((hGrad₂ _ hy).contDiffAt (W.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    have hZD := (hZa.hasFDerivAt.prodMk hZg.hasFDerivAt)
    rw [(hFD.hasFDerivAt.comp y hZD).fderiv]
    rfl
  have hFirstEq : (fun y => fderiv ℝ J y (b i.1)) =ᶠ[nhds x]
      fun y => fderiv ℝ F (Z y) (Dz i.1 y) := by
    filter_upwards [W.isOpen.mem_nhds hx] with y hy
    exact hFirst i.1 y hy
  have hDZa := (((ha _ hx).contDiffAt (W.isOpen.mem_nhds hx)).differentiableAt (by norm_num))
  have hDZg := (((hGrad₂ _ hx).contDiffAt (W.isOpen.mem_nhds hx)).differentiableAt (by norm_num))
  have hDZa' := ((((ha.fderiv_of_isOpen W.isOpen (by norm_num)) :
      ContDiffOn ℝ 3 (fderiv ℝ a) W).clm_apply (g := fun _ => b i.1) contDiffOn_const
      x hx).contDiffAt (W.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have hDZg' := (((hGrad₂.fderiv_of_isOpen W.isOpen (by norm_num)).clm_apply
      (g := fun _ => b i.1) contDiffOn_const x hx).contDiffAt (W.isOpen.mem_nhds hx)).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hDFD := (((hF.fderiv_of_isOpen hS (by norm_num) :
      ContDiffOn ℝ 2 (fderiv ℝ F) S) _ (hMaps hx)).contDiffAt (hS.mem_nhds (hMaps hx))).differentiableAt
      (by norm_num)
  have hD := (hDFD.hasFDerivAt.comp x (hDZa.hasFDerivAt.prodMk hDZg.hasFDerivAt)).clm_apply
    (hDZa'.hasFDerivAt.prodMk hDZg'.hasFDerivAt)
  have hUse (k : Fin 2) : fderiv ℝ (∇ u) x (b k) = ∑ j : Fin 2, v (k, j) x • b j := by
    rw [← gradient_directional_fderiv_eq (hu.of_le (by norm_num)) (b k) hx]
    conv_lhs => rw [← (b).sum_repr (∇ (fun y => fderiv ℝ u y (b k)) x)]
    simp only [(b).repr_apply_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm, inner_gradient_left]
  have hTop : fderiv ℝ (fun y => fderiv ℝ (∇ u) y (b i.1)) x (b i.2) = ∇ (v i) x := by
    have hD₁ : ContDiffOn ℝ 2 (fun y => fderiv ℝ u y (b i.1)) W :=
      (hu.fderiv_of_isOpen W.isOpen (by norm_num)).clm_apply contDiffOn_const
    have hEq : (∇ (fun y => fderiv ℝ u y (b i.1))) =ᶠ[nhds x]
        fun y => fderiv ℝ (∇ u) y (b i.1) := by
      filter_upwards [W.isOpen.mem_nhds hx] with y hy
      exact gradient_directional_fderiv_eq (hu.of_le (by norm_num)) (b i.1) hy
    have hh := gradient_directional_fderiv_eq hD₁ (b i.2) hx
    rw [hEq.fderiv_eq] at hh
    exact hh.symm
  change fderiv ℝ (fun y => fderiv ℝ J y (b i.1)) x (b i.2) = _
  change HasFDerivAt (fun y => fderiv ℝ F (Z y) (Dz i.1 y)) _ x at hD
  rw [hFirstEq.fderiv_eq, hD.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply]
  change fderiv ℝ F (Z x)
      (fderiv ℝ (fun y => fderiv ℝ a y (b i.1)) x (b i.2),
        fderiv ℝ (fun y => fderiv ℝ (∇ u) y (b i.1)) x (b i.2)) +
      fderiv ℝ (fderiv ℝ F) (Z x) (Dz i.2 x) (Dz i.1 x) = _
  rw [hTop]
  unfold secondFluxStructuredSource secondFluxLowerRead quasilinearPrincipal
  simp only [sub_neg_eq_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [show Dz i.1 x = (fderiv ℝ a x (b i.1), ∑ j : Fin 2, v (i.1, j) x • b j) by dsimp [Dz]; rw [hUse],
    show Dz i.2 x = (fderiv ℝ a x (b i.2), ∑ j : Fin 2, v (i.2, j) x • b j) by dsimp [Dz]; rw [hUse]]
  rw [show (fderiv ℝ (fun y => fderiv ℝ a y (b i.1)) x (b i.2), ∇ (v i) x) =
    (0, ∇ (v i) x) + (fderiv ℝ (fun y => fderiv ℝ a y (b i.1)) x (b i.2), 0) by simp]
  rw [map_add, add_assoc]

end

#print axioms quasilinear_secondDirectional_chain
end PLaplaceGenus.Wolff
