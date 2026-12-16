import WolffAmbientCoframe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

open Filter Set Function Bundle TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

local notation "IP" => 𝓘(ℝ, P)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Extend the actual logarithmic conductivity differential in the
developing frame to the Euclidean slow parameter space. -/
theorem exists_ambientLogConductivity_of_embedding
    (e : SmoothEmbedding I IP ∞ M P) {K : Set M} (hK : IsCompact K)
    (γ : M → ℝ) (hγ : ContMDiff I IR ∞ γ) (hpos : ∀ x, 0 < γ x)
    (X : (i : Fin 2) → (x : M) → TangentSpace I x)
    (hX : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M))) :
    ∃ ℓ : P → Fin 2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ℓ ∧
      ∀ x ∈ K, ∀ i, ℓ (e x) i = mvfderiv I (Real.log ∘ γ) x (X i x) := by
  have hlog : ContMDiff I IR ∞ (Real.log ∘ γ) := by
    intro x
    exact ((Real.contDiffAt_log.mpr (hpos x).ne').contMDiffAt).comp x hγ.contMDiffAt
  let d (i : Fin 2) : C^∞⟮I, M; IR, ℝ⟯ :=
    ⟨fun x => mvfderiv I (Real.log ∘ γ) x (X i x),
      (hlog.contMDiff_mvfderiv_apply (by simp)).comp (hX i)⟩
  choose A hA hAc hAU using fun i => e.exists_contMDiffMap_extension_hasCompactSupport
    (d i) hK isOpen_univ (subset_univ _)
  refine ⟨fun q i => A i q,contDiff_pi.mpr (fun i => ?_),fun x hx i => hA i hx⟩
  exact ((A i).contMDiff.contDiff).of_le (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_ambientLogConductivity_of_embedding
