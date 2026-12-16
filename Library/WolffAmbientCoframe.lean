import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section

open Filter Set Function Bundle TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff

-- Unified-env adaptation: local copy of the (private) bridge lemma of
-- TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic; statement and proof unchanged.
section AmbientBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem mvfderiv_apply_eq_mfderiv_apply
    (f : M → F) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = mfderiv I 𝓘(𝕜, F) f x v := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply]
  exact NormedSpace.fromTangentSpace_apply _ _

end AmbientBridge

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

local notation "IP" => 𝓘(ℝ, P)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Push smooth coframe fields into an auxiliary Euclidean embedding,
then extend their ambient vector values with compact support near a
compact part of the embedded surface. -/
theorem exists_ambientCoframe_of_embedding
    (e : SmoothEmbedding I IP ∞ M P) {K : Set M} (hK : IsCompact K)
    (X : (i : Fin 2) → (x : M) → TangentSpace I x)
    (hX : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x,X i x⟩ : TangentBundle I M))) :
    ∃ Y : Fin 2 → P → P,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) ∧
      (∀ i, HasCompactSupport (Y i)) ∧
      ∀ i x, x ∈ K → Y i (e x) = mvfderiv I e x (X i x) := by
  have he : ContMDiff I IP ∞ e := e.contMDiff
  let V (i : Fin 2) : C^∞⟮I, M; IP, P⟯ :=
    ⟨fun x => mvfderiv I e x (X i x), (he.contMDiff_mvfderiv_apply (by simp)).comp (hX i)⟩
  choose W hW hWc hWS using fun i => e.exists_contMDiffMap_extension_hasCompactSupport
    (V i) hK isOpen_univ (subset_univ _)
  refine ⟨fun i => W i, fun i => ?_,hWc,fun i x hx => hW i hx⟩
  exact (W i).contMDiff.contDiff

omit [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ P] in
/-- Taking a derivative in an extended coframe on the embedded surface
agrees with its intrinsic directional derivative. The function only
needs to agree with the ambient read on a neighborhood. -/
theorem ambient_coframe_deriv_eq
    (e : SmoothEmbedding I IP ∞ M P) (b : P → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {f : M → ℝ} {x : M}
    (hf : b ∘ e =ᶠ[𝓝 x] f)
    (y : P) (v : TangentSpace I x) (hY : y = mvfderiv I e x v) :
    fderiv ℝ b (e x) y = mvfderiv I f x v := by
  rw [← hf.mvfderiv_eq]
  have he := (e.contMDiff x).mdifferentiableAt (by simp)
  have hbd := (hb.differentiable (by simp) (e x)).mdifferentiableAt
  rw [mvfderiv_comp_apply x hbd he]
  rw [← mvfderiv_apply_eq_mfderiv_apply e x v, ← hY]
  rw [mvfderiv_eq_fderiv]
  rfl

omit [IsManifold I ∞ M] in
/-- An intrinsic modulation can be transferred to a compactly
supported ambient smooth function, preserving the coframe derivative
on the interior of the protected compact set. -/
theorem exists_ambient_modulation_of_embedding
    (e : SmoothEmbedding I IP ∞ M P) {K : Set M} (hK : IsCompact K)
    (f : C^∞⟮I, M; IR, ℝ⟯)
    (X : (i : Fin 2) → (x : M) → TangentSpace I x)
    (Y : Fin 2 → P → P)
    (hY : ∀ i x, x ∈ K → Y i (e x) = mvfderiv I e x (X i x)) :
    ∃ b : P → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      EqOn (b ∘ e) f K ∧
      ∀ i x, x ∈ interior K →
        fderiv ℝ b (e x) (Y i (e x)) = mvfderiv I f x (X i x) := by
  obtain ⟨b, hbEq, hbSup, _⟩ := e.exists_contMDiffMap_extension_hasCompactSupport
    f hK isOpen_univ (subset_univ _)
  have hb := b.contMDiff.contDiff.of_le (show (⊤ : ℕ∞) ≤ ∞ by simp)
  refine ⟨b,hb,hbSup,hbEq,fun i x hx => ?_⟩
  exact ambient_coframe_deriv_eq e b hb
    (hbEq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx))
    (Y i (e x)) (X i x) (hY i x (interior_subset hx))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_ambientCoframe_of_embedding
#print axioms PLaplaceGenus.Wolff.exists_ambient_modulation_of_embedding
