import Proof.WolffBoundedParametricHomeomorph
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section
open Filter Function Set
open scoped ContDiff Topology BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} [Fintype ι]

/-- Select the actual adapted maps on a finite sheet cover at a common
wavelength threshold, with one bound on their scaled inverse jets. -/
theorem exists_finite_bounded_parametricAdaptedHomeomorph {p : ℝ} (hp : 1 < p)
    (b θ : ι → ℝ × E → ℝ) (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i)) (L K U : ι → Set E)
    (hL : ∀ i, IsCompact (L i)) (hK : ∀ i, IsCompact (K i))
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, U i ⊆ K i)
    (hsupp : ∀ i h, h ∈ Icc (0 : ℝ) 1 → ∀ q ∉ L i, b i (h,q) = 0 ∧ θ i (h,q) = 0) :
    ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧ ∃ F : ℝ → ι → E ≃ₜ E,
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
        (F h i : E → E) = euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h) ∧
        ContDiff ℝ (⊤ : ℕ∞) (F h i : E → E) ∧
        ContDiff ℝ (⊤ : ℕ∞) ((F h i).symm : E → E) ∧
        let S := F h i '' U i
        IsOpen S ∧ MapsTo (F h i).symm S (K i) ∧
        ∀ x ∈ S,
          ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
          h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A ∧
          h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A := by
  classical
  choose r C hr _ hC hData using fun i =>
    exists_bounded_parametricModulatedAdaptedHomeomorph hp (b i) (θ i) (hb i) (hθ i)
      (hL i) (hsupp i) (hK i) (hU i) (hKU i)
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h ∈ Ioc (0 : ℝ) (r i) :=
    Filter.eventually_all.mpr fun i => mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨r i,hr i,Subset.rfl⟩
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hAll
  let A := 1 + ∑ i, C i
  have hCnonneg (i : ι) : 0 ≤ C i := zero_le_one.trans (hC i)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hCnonneg i)
  have hCA (i : ι) : C i ≤ A :=
    (Finset.single_le_sum (f := C) (fun j _ => hCnonneg j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let ε := min δ 1
  have hdom {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) ε) : ∀ i, h ∈ Ioc (0 : ℝ) (r i) :=
    hsub ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  let F (h : ℝ) (i : ι) : E ≃ₜ E :=
    if hh : h ∈ Ioc (0 : ℝ) ε then (hData i h (hdom hh i)).choose else Homeomorph.refl E
  refine ⟨ε,A,lt_min hδ zero_lt_one,min_le_right ..,hA,F,?_⟩
  intro h hh i
  let G := (hData i h (hdom hh i)).choose
  have hF : F h i = G := by
    dsimp only [F,G]
    split
    · rfl
    · rename_i hn
      exact (hn hh).elim
  obtain ⟨he,hf,hi,hBound⟩ := (hData i h (hdom hh i)).choose_spec
  rw [hF]
  refine ⟨he,hf,hi,G.isOpenMap _ (hU i),?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    simpa using hKU i hq
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hBound x hx
    exact ⟨h₁.trans (hCA i),h₂.trans (hCA i),h₃.trans (hCA i)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_finite_bounded_parametricAdaptedHomeomorph
