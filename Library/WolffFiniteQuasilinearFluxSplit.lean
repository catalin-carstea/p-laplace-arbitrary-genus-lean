import WolffFiniteQuasilinearJetSource

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace Finset
open scoped ContDiff Gradient InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every highest ordered basis derivative of the nonlinear flux
splits into the same gradient-linearized principal part and the
checked smooth structured source. -/
theorem quasilinearBasisWord_fluxSplit
    {W : Opens E} {k : ℕ} (hk : 0 < k) {a : E → X} {u : E → ℝ}
    (ha : ContDiffOn ℝ (k : ℕ∞ω) a W) (hu : ContDiffOn ℝ (k + 1 : ℕ) u W)
    {F : X × E → E} {S : Set (X × E)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ (k : ℕ∞ω) F S)
    (hMap : MapsTo (fun x => (a x, ∇ u x)) W S)
    (i : Fin k → Fin 2) {x : E} (hx : x ∈ W) :
    basisWordDerivative i (fun y => F (a y, ∇ u y)) x =
      quasilinearPrincipal F (a x, ∇ u x) (∇ (basisWordDerivative i u) x) -
      quasilinearBasisWordSource F hk i
        (quasilinearLowerJetsRead k a u x, fun j => basisWordDerivative j u x) := by
  classical
  let Z (y : E) := (a y, ∇ u y)
  have hg : ContDiffOn ℝ (k : ℕ∞ω) (∇ u) W :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen W.isOpen (by simp))
  have hZ : ContDiffOn ℝ (k : ℕ∞ω) Z W := ha.prodMk hg
  have hn := W.isOpen.mem_nhds hx
  have hZa := (hZ x hx).contDiffAt hn
  have hFa := (hF _ (hMap hx)).contDiffAt (hS.mem_nhds (hMap hx))
  have hRead (j : ℕ) (hj : j ≤ k) (l : Fin j → Fin 2) :
      iteratedFDeriv ℝ j Z x (b ∘ l) =
        (basisWordDerivative l a x, basisWordDerivative l (∇ u) x) := by
    unfold Z
    rw [iteratedFDeriv_prodMk ((ha x hx).contDiffAt hn) ((hg x hx).contDiffAt hn) (by exact_mod_cast hj)]
    change (iteratedFDeriv ℝ j a x (b ∘ l), iteratedFDeriv ℝ j (∇ u) x (b ∘ l)) = _
    rw [iteratedFDeriv_apply_basisWord (ha.of_le (by exact_mod_cast hj)) l hx,
      iteratedFDeriv_apply_basisWord (hg.of_le (by exact_mod_cast hj)) l hx]
  change basisWordDerivative i (F ∘ Z) x = _
  rw [← iteratedFDeriv_apply_basisWord (hF.comp hZ hMap) i hx,
    iteratedFDeriv_comp_apply_split hk hZa hFa, hRead k le_rfl i]
  have hTop : basisWordDerivative i (∇ u) x = ∇ (basisWordDerivative i u) x :=
    directionalWordRead_gradient_eq ((List.ofFn i).map b) (by simpa using hu) hx
  rw [hTop]
  unfold quasilinearBasisWordSource quasilinearPrincipal
  simp only [sub_neg_eq_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  simp only [quasilinearLowerJetsRead, basisWordJetsRead]
  rw [← add_assoc, ← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero, Z]
  congr 1
  let q (c : OrderedFinpartition k) := iteratedFDeriv ℝ c.length F (Z x)
    (fun j => iteratedFDeriv ℝ (c.partSize j) Z x ((b ∘ i) ∘ c.emb j))
  have hSum : (∑ c ∈ Finset.univ.erase (singleBlockPartition k hk), q c) =
      ∑ c : {c : OrderedFinpartition k // c ≠ singleBlockPartition k hk}, q c.val := by
    rw [← Finset.subtype_univ (fun c : OrderedFinpartition k => c ≠ singleBlockPartition k hk),
      Finset.sum_subtype_eq_sum_filter, Finset.filter_ne']
  rw [show (∑ c ∈ Finset.univ.erase (singleBlockPartition k hk),
    iteratedFDeriv ℝ c.length F (a x, ∇ u x)
      (fun j => iteratedFDeriv ℝ (c.partSize j) Z x ((b ∘ i) ∘ c.emb j))) =
      ∑ c : {c : OrderedFinpartition k // c ≠ singleBlockPartition k hk}, q c.val from hSum]
  apply Finset.sum_congr rfl
  intro c _
  unfold q
  congr 1
  funext j
  rw [show ((b ∘ i) ∘ c.val.emb j) = b ∘ (i ∘ c.val.emb j) from rfl,
    hRead _ (c.val.partSize_le j)]
  have hSub := quasilinearGradientSubjet_read (a := a)
    (orderedFinpartition_partSize_lt_of_ne_singleBlock hk c.val c.property j)
    (i ∘ c.val.emb j) hu hx
  exact congrArg (fun v => (basisWordDerivative (i ∘ c.val.emb j) a x, v)) hSub.symm

#print axioms quasilinearBasisWord_fluxSplit
end PLaplaceGenus.Wolff
