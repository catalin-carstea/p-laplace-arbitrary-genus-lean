import WolffAdaptedPzeroPiola

noncomputable section

open Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Matrix BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The background flux is smooth on an adapted chart when the smooth
radial extension agrees with the physical flux at the raw profile. -/
theorem contDiffOn_wolffAdaptedBackgroundFlux
    {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    (γ : E → ℝ) (P : E → Mat₂) (a : E → E) (β Z J : E → E)
    {S : Set E} (hγ : ContDiffOn ℝ ∞ γ S) (hβ : ContDiffOn ℝ ∞ β S)
    (hP : ∀ i j, ContDiffOn ℝ ∞ (fun x => P x i j) S)
    (hZ : ContDiffOn ℝ ∞ Z S) (hJ : ContDiff ℝ ∞ J)
    (hPpos : ∀ x ∈ S, 0 < (P x).det)
    (ha : ∀ x ∈ S, a x = Real.exp (((β x) 0 - x 0) / h) • Z x)
    (hAgree : EqOn (J ∘ Z) (radialPFlux p ∘ Z) S) :
    ContDiffOn ℝ ∞ (wolffAdaptedBackgroundFlux p h γ P a) S := by
  let w (x : E) := physicalWolffFluxWeight p h (β x)
  let F (x : E) : E := WithLp.toLp 2
    ((P x).det⁻¹ • (P x *ᵥ WithLp.ofLp (w x • (γ x • J (Z x)))))
  have hw : ContDiffOn ℝ ∞ w S := by
    unfold w physicalWolffFluxWeight
    have hFirst : ContDiffOn ℝ ∞ (fun x => (β x) 0) S :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hβ
    exact contDiffOn_const.mul ((contDiffOn_const.mul hFirst).div_const h).exp
  have hdet : ContDiffOn ℝ ∞ (fun x => (P x).det) S := by
    simp only [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
  have hInv : ContDiffOn ℝ ∞ (fun x => (P x).det⁻¹) S :=
    hdet.inv fun x hx => (hPpos x hx).ne'
  have hJZ (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => J (Z x) j) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (hJ.comp_contDiffOn hZ)
  have hF : ContDiffOn ℝ ∞ F S := by
    apply (contDiffOn_piLp 2).2
    intro i
    change ContDiffOn ℝ ∞ (fun x => (P x).det⁻¹ *
      ∑ j, P x i j * (w x * (γ x * J (Z x) j))) S
    exact hInv.mul (ContDiffOn.sum (s := Finset.univ) (fun j _ => (hP i j).mul (hw.mul (hγ.mul (hJZ j)))))
  refine hF.congr fun x hx => ?_
  apply WithLp.ofLp_injective
  rw [wolffAdaptedBackgroundFlux_piola_pointwise hp hh γ P a (β x) x (Z x) (hPpos x hx) (ha x hx)]
  change _ = (P x).det⁻¹ • (P x *ᵥ WithLp.ofLp (w x • (γ x • J (Z x))))
  have hSame : J (Z x) = radialPFlux p (Z x) := hAgree hx
  rw [hSame]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contDiffOn_wolffAdaptedBackgroundFlux
