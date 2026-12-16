import WolffBasisWordChartJets
import WolffIteratedFluxChainSplit
import WolffSmoothMultilinearEvaluation
import WolffQuasilinearSecondDirectionalRead

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace Finset
open scoped ContDiff Gradient InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev Words (k : ℕ) := Fin k → Fin 2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev QuasilinearLowerJets (X : Type*) (k : ℕ) :=
  (X × E) × BasisWordJets X (k + 1) × BasisWordJets E (k - 1)

def quasilinearLowerJetsRead (k : ℕ) (a : E → X) (u : E → ℝ) (x : E) :
    QuasilinearLowerJets X k :=
  ⟨(a x, ∇ u x), basisWordJetsRead (k + 1) a x, basisWordJetsRead (k - 1) (∇ u) x⟩

/-- A subword derivative of the gradient is either a lower jet, or the
gradient reconstructed from the top-order scalar family. -/
def quasilinearGradientSubjet {k j : ℕ} (hj : j < k) (l : Words j)
    (y : QuasilinearLowerJets X k × (Words k → ℝ)) : E :=
  if hlow : j < k - 1 then
    y.1.2.2 ⟨j, hlow⟩ l
  else
    have he : j + 1 = k := by omega
    ∑ t : Fin 2, y.2 (Fin.cons t l ∘ Fin.cast he.symm) • b t

/-- The exact lower-order part of the differentiated flux depends
smoothly on the lower coefficient/solution jets and the top scalar
family. The sign convention is principal minus source. -/
def quasilinearBasisWordSource (F : X × E → E) {k : ℕ} (hk : 0 < k) (i : Words k)
    (y : QuasilinearLowerJets X k × (Words k → ℝ)) : E :=
  -(fderiv ℝ F y.1.1 (y.1.2.1 ⟨k, Nat.lt_succ_self k⟩ i, 0) +
    ∑ c : {c : OrderedFinpartition k // c ≠ singleBlockPartition k hk},
      iteratedFDeriv ℝ c.val.length F y.1.1
        (fun j =>
          (y.1.2.1 ⟨c.val.partSize j, (c.val.partSize_le j).trans_lt (Nat.lt_succ_self k)⟩
            (i ∘ c.val.emb j),
          quasilinearGradientSubjet
            (orderedFinpartition_partSize_lt_of_ne_singleBlock hk c.val c.property j)
            (i ∘ c.val.emb j) y)))

theorem contDiff_quasilinearGradientSubjet {k j : ℕ} (hj : j < k) (l : Words j) :
    ContDiff ℝ 2 (quasilinearGradientSubjet (X := X) hj l) := by
  let D := QuasilinearLowerJets X k × (Words k → ℝ)
  have hLo : ContDiff ℝ 2 (fun y : D => y.1.2.2) := contDiff_fst.snd.snd
  have hHi : ContDiff ℝ 2 (fun y : D => y.2) := contDiff_snd
  unfold quasilinearGradientSubjet
  split
  · rename_i hlow
    exact (contDiff_pi.mp ((contDiff_pi.mp hLo) ⟨j, hlow⟩)) l
  · apply ContDiff.sum
    intro t _
    have hCoord (w : Words k) : ContDiff ℝ 2 (fun y : D => y.2 w) :=
      (contDiff_pi.mp hHi) w
    exact (hCoord _).smul (contDiff_const (c := b t))

theorem contDiffOn_quasilinearBasisWordSource {F : X × E → E} {k : ℕ} (hk : 0 < k)
    {S : Set (X × E)} (hS : IsOpen S) (hF : ContDiffOn ℝ (k + 2 : ℕ) F S)
    (i : Words k) :
    ContDiffOn ℝ 2 (quasilinearBasisWordSource F hk i) ((fun y => y.1.1) ⁻¹' S) := by
  let D := QuasilinearLowerJets X k × (Words k → ℝ)
  let V : Set D := (fun y => y.1.1) ⁻¹' S
  let P (y : D) := y.1.1
  have hP : ContDiff ℝ 2 P := contDiff_fst.comp contDiff_fst
  have hMP : MapsTo P V S := fun _ hx => hx
  have hDF₀ : ContDiffOn ℝ 2 (fderiv ℝ F) S :=
    hF.fderiv_of_isOpen hS (by exact_mod_cast (show 2 + 1 ≤ k + 2 by omega))
  have hDF : ContDiffOn ℝ 2 (fun y : D => fderiv ℝ F (P y)) V :=
    hDF₀.comp hP.contDiffOn hMP
  have hDA (j : Fin (k + 1)) (w : Words j.val) :
      ContDiff ℝ 2 (fun y : D => y.1.2.1 j w) := by
    have h : ContDiff ℝ 2 (fun y : D => y.1.2.1) := contDiff_fst.snd.fst
    exact (contDiff_pi.mp ((contDiff_pi.mp h) j)) w
  unfold quasilinearBasisWordSource
  apply ContDiffOn.neg
  apply ContDiffOn.add
  · exact hDF.clm_apply ((hDA ⟨k, Nat.lt_succ_self k⟩ i).prodMk contDiff_const).contDiffOn
  · apply ContDiffOn.sum
    intro c _
    have hDeriv : ContDiffOn ℝ 2 (iteratedFDeriv ℝ c.val.length F) S := by
      intro x hx
      have hD : ContDiffAt ℝ 2 (iteratedFDeriv ℝ c.val.length F) x :=
        ((hF x hx).contDiffAt (hS.mem_nhds hx)).iteratedFDeriv_right
          (by exact_mod_cast (show 2 + c.val.length ≤ k + 2 by have := c.val.length_le; omega))
      exact hD.contDiffWithinAt
    apply contDiffOn_multilinear_eval (hDeriv.comp hP.contDiffOn hMP)
    intro j
    exact ((hDA ⟨c.val.partSize j, (c.val.partSize_le j).trans_lt (Nat.lt_succ_self k)⟩
      (i ∘ c.val.emb j)).prodMk
      (contDiff_quasilinearGradientSubjet _ (i ∘ c.val.emb j))).contDiffOn

theorem quasilinearGradientSubjet_read {k j : ℕ} (hj : j < k) (l : Words j)
    {W : Opens E} {a : E → X} {u : E → ℝ} (hu : ContDiffOn ℝ (k + 1 : ℕ) u W)
    {x : E} (hx : x ∈ W) :
    quasilinearGradientSubjet hj l
        (quasilinearLowerJetsRead k a u x, fun i => basisWordDerivative i u x) =
      basisWordDerivative l (∇ u) x := by
  unfold quasilinearGradientSubjet
  split
  · rfl
  · rename_i h
    have he : j + 1 = k := by omega
    subst k
    simpa [Function.comp_def] using
      (basisWordDerivative_gradient_eq (hu.of_le (by simp)) l hx).symm

#print axioms contDiffOn_quasilinearBasisWordSource
#print axioms quasilinearGradientSubjet_read
end PLaplaceGenus.Wolff
