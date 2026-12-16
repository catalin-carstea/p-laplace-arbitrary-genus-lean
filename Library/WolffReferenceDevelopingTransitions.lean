import WolffReferenceDevelopingWindows
import WolffFixedDevelopingTransition
import WolffFixedReferenceTransition
import WolffMovingProtectedWindows

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold BigOperators

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Both directions of the fixed chart changes have smooth extensions
with common derivative bounds and positive determinant floors. -/
theorem exists_fixed_referenceDevelopingTransitions
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (hSrc : ∀ i, (e i).source ⊆ (c i).source ∩ (HS).interior M)
    {D G : Set M} (Q : ReferenceDevelopingWindows c e D G) :
    ∃ (g r : ι → E → E) (L m : ℝ), 0 ≤ L ∧ 0 < m ∧
      ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i) ∧ ContDiff ℝ (⊤ : ℕ∞) (r i) ∧
        EqOn (g i) (Q.transition i) (Q.K₁ i) ∧
        EqOn (r i) (Q.transition i).symm (Q.L₁ i) ∧
        (∀ q ∈ Q.K₁ i, m ≤ |(fderiv ℝ (g i) q).det| ∧
          ‖iteratedFDeriv ℝ 1 (g i) q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 (g i) q‖ ≤ L) ∧
        (∀ q ∈ Q.L₁ i, m ≤ |(fderiv ℝ (r i) q).det| ∧
          ‖iteratedFDeriv ℝ 1 (r i) q‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 (r i) q‖ ≤ L) := by
  classical
  choose g Lg mg hg using fun i => exists_fixed_developingTransition (c i) (hc i) κ hκ hImm
    (e i) (he i) (Q.buffers i).2.1 (Q.buffers i).2.2.2.2.2.1 (Q.reference_inverse_maps i)
  choose r Lr mr hr using fun i => exists_fixed_referenceTransition (c i) (hc i) κ hκ hImm
    (e i) (he i) (hSrc i) (Q.developing_buffers i).2.1 (Q.developing_buffers i).2.2.2.2.2
  let C (i : ι) := max (Lg i) (Lr i)
  let L := ∑ i, C i
  have hC₀ (i : ι) : 0 ≤ C i := (hg i).2.1.trans (le_max_left ..)
  have hCL (i : ι) : C i ≤ L := Finset.single_le_sum (f := C) (fun j _ => hC₀ j) (Finset.mem_univ i)
  obtain ⟨m,hm,hmi⟩ := exists_pos_le_finite (fun i => min (mg i) (mr i))
    (fun i => lt_min (hg i).2.2.1 (hr i).2.2.1)
  refine ⟨g,r,L,m,Finset.sum_nonneg fun i _ => hC₀ i,hm,fun i => ?_⟩
  obtain ⟨hgS,_,_,_,hgNear,hgRead,hgJet⟩ := hg i
  obtain ⟨hrS,_,_,_,hrNear,hrRead,hrJet⟩ := hr i
  have lg : Lg i ≤ L := (le_max_left ..).trans (hCL i)
  have lr : Lr i ≤ L := (le_max_right ..).trans (hCL i)
  refine ⟨hgS,hrS,?_,?_,?_,?_⟩
  · intro q hq
    rw [Q.forward i]
    exact (hgNear q hq).self_of_nhds.trans (he i (Q.reference_inverse_maps i hq)).symm
  · intro q hq
    rw [Q.backward i]
    exact (hrNear q hq).self_of_nhds
  · intro q hq
    exact ⟨((hmi i).trans (min_le_left ..)).trans (hgRead q hq).2.2,
      (hgJet q hq).1.trans lg,(hgJet q hq).2.trans lg⟩
  · intro q hq
    exact ⟨((hmi i).trans (min_le_right ..)).trans (hrRead q hq).2.2,
      (hrJet q hq).1.trans lr,(hrJet q hq).2.trans lr⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fixed_referenceDevelopingTransitions
