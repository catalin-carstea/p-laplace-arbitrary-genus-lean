import SurfaceSmoothCollar
import SurfaceCollarTime

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))
abbrev Boundary (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ↥((𝓡∂ 2).boundary M)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The Hausdorff realization of the open gluing, keeping the original
surface as the graph of its boundary defining function. -/
abbrev Ambient (f : M → ℝ) (a : ℝ) :=
  {q : M × ℝ // q.2 = f q.1 ∨ q.1 ∈ (𝓡∂ 2).boundary M ∧ -a < q.2 ∧ q.2 < 0}

def embed (f : M → ℝ) (a : ℝ) (x : M) : Ambient f a := ⟨(x, f x), Or.inl rfl⟩
def time {f : M → ℝ} {a : ℝ} (q : Ambient f a) : ℝ := q.val.2

theorem continuous_time {f : M → ℝ} {a : ℝ} : Continuous (time : Ambient f a → ℝ) :=
  continuous_snd.comp continuous_subtype_val

theorem isEmbedding_embed {f : M → ℝ} {a : ℝ} (hf : Continuous f) :
    IsEmbedding (embed f a) := by
  have hval : IsEmbedding (fun q : Ambient f a ↦ q.val) := IsEmbedding.subtypeVal
  apply hval.of_comp_iff.mp
  exact IsEmbedding.of_comp (continuous_id.prodMk hf) continuous_fst
    (show IsEmbedding (fun x : M ↦ x) from IsEmbedding.id)

theorem range_embed {f : M → ℝ} {a : ℝ} (hf : ∀ x, 0 ≤ f x) :
    range (embed f a) = {q | 0 ≤ time q} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact hf x
  · intro hq
    rcases q.property with h | ⟨_, _, hn⟩
    · exact ⟨q.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩
    · exact (not_lt_of_ge hq hn).elim

theorem isCompact_range_embed [CompactSpace M] {f : M → ℝ} {a : ℝ} (hf : Continuous f) :
    IsCompact (range (embed f a)) :=
  isCompact_range (isEmbedding_embed hf).continuous

def Interior (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] :
    Opens M := ⟨(𝓡∂ 2).interior M, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩

theorem range_embedInterior [IsManifold HS ∞ M]
    {f : M → ℝ} {a : ℝ} (hf : ∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M) :
    range (embed f a ∘ (Subtype.val : Interior M → M)) = {q | 0 < time q} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact (hf x.val).2 x.property
  · intro hq
    rcases q.property with h | ⟨_, _, hn⟩
    · exact ⟨⟨q.val.1, (hf _).1 (by rw [← h]; exact hq)⟩, Subtype.ext (Prod.ext rfl h.symm)⟩
    · exact (lt_asymm hq hn).elim

theorem isOpenEmbedding_embedInterior [IsManifold HS ∞ M]
    {f : M → ℝ} {a : ℝ} (hc : Continuous f)
    (hf : ∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M) :
    IsOpenEmbedding (embed f a ∘ (Subtype.val : Interior M → M)) :=
  ⟨(isEmbedding_embed hc).comp IsEmbedding.subtypeVal,
    by rw [range_embedInterior hf]; exact isOpen_lt continuous_const continuous_time⟩

end PLaplaceGenus.SurfaceExtension
