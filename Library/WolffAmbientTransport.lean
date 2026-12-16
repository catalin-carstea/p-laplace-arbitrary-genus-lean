import WolffAmbientCoframe
import SurfaceDevelopingTransportSolvability
import Proof.WolffTransportCoframePerturbation

noncomputable section

open Filter Function Set Bundle TauCeti
open scoped ContDiff Manifold Topology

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

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "SB" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M N H Q P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace H]
  {I : ModelWithCorners ℝ Q H} [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)

omit [IsManifold I ∞ N] in
/-- Transfer the coupled surface transport solver to the ambient
Euclidean coframe used by the finite modulation recursion. -/
theorem exists_ambientTransport_of_surfaceSolver
    (κ : M → E) (hκ : ContMDiff SB IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB IE κ x))
    (j : N → M) (hj : ContMDiff I SB ∞ j) (hjInt : ∀ x, j x ∈ (SB).interior M)
    (e : SmoothEmbedding I IP ∞ N P) (v : M → P)
    (hv : ContMDiff SB IP ∞ v) (he : ∀ x, e x = v (j x))
    {K : Set N} (hK : IsCompact K)
    (X : (i : Fin 2) → (x : N) → TangentSpace I x)
    (hX : ∀ i x, mfderiv I IE (κ ∘ j) x (X i x) = EuclideanSpace.basisFun (Fin 2) ℝ i)
    (Y : Fin 2 → P → P)
    (hY : ∀ i x, x ∈ K → Y i (e x) = mvfderiv I e x (X i x))
    (hSolve : ∀ G₁ G₂ : M → ℝ, ContMDiff SB IR ∞ G₁ → ContMDiff SB IR ∞ G₂ →
      ∃ b θ : M → ℝ, ContMDiffOn SB IR ∞ b ((SB).interior M) ∧
        ContMDiffOn SB IR ∞ θ ((SB).interior M) ∧
        (∀ x ∈ (SB).interior M, surfaceDevelopingDualDerivative κ 0 b x -
          surfaceDevelopingDualDerivative κ 1 θ x = G₁ x) ∧
        (∀ x ∈ (SB).interior M, surfaceDevelopingDualDerivative κ 0 θ x +
          surfaceDevelopingDualDerivative κ 1 b x = G₂ x)) :
    ∀ f g : P → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ∃ b θ : P → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
        (∃ C : ℝ, ∀ q, |b q| ≤ C) ∧
        ∀ q ∈ e '' interior K, modulationTransport Y b θ q = (f q,g q) := by
  intro f g hf hg
  obtain ⟨bM,θM,hbM,hθM,hEq₀,hEq₁⟩ :=
    hSolve (f ∘ v) (g ∘ v) ((hf.contMDiff).comp hv)
      ((hg.contMDiff).comp hv)
  let bN : C^∞⟮I, N; IR, ℝ⟯ := ⟨bM ∘ j,hbM.comp_contMDiff hj hjInt⟩
  let θN : C^∞⟮I, N; IR, ℝ⟯ := ⟨θM ∘ j,hθM.comp_contMDiff hj hjInt⟩
  obtain ⟨b,hb,hbc,_,hbRead⟩ := exists_ambient_modulation_of_embedding e hK bN X Y hY
  obtain ⟨θ,hθ,_,_,hθRead⟩ := exists_ambient_modulation_of_embedding e hK θN X Y hY
  obtain ⟨C,hC⟩ := hbc.exists_bound_of_continuous hb.continuous
  have hDual (i : Fin 2) (x : N) :
      mfderiv I SB j x (X i x) = surfaceDevelopingDualVector κ i (j x) := by
    apply hImm (j x)
    have hD := mfderiv_comp x (hκ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    rw [mfderiv_surfaceDevelopingDualVector κ hImm]
    exact (DFunLike.congr_fun hD (X i x)).symm.trans (hX i x)
  have hChain (w : M → ℝ) (hw : ContMDiffOn SB IR ∞ w ((SB).interior M)) (i : Fin 2) (x : N) :
      mvfderiv I (w ∘ j) x (X i x) = surfaceDevelopingDualDerivative κ i w (j x) := by
    have hi : IsOpen ((SB).interior M) := (SB).isOpen_interior (n := ∞) (by simp)
    have hwD := ((hw.contMDiffAt (hi.mem_nhds (hjInt x))).mdifferentiableAt (by simp))
    rw [mvfderiv_comp_apply x hwD (hj.mdifferentiableAt (by simp)),
      mvfderiv_apply_eq_mfderiv_apply, hDual]
    rfl
  refine ⟨b,θ,hb,hθ,⟨C,by simpa only [Real.norm_eq_abs] using hC⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simp only [modulationTransport]
  rw [hbRead 0 x hx, hbRead 1 x hx, hθRead 0 x hx, hθRead 1 x hx]
  change (mvfderiv I (bM ∘ j) x (X 0 x) - mvfderiv I (θM ∘ j) x (X 1 x),
    mvfderiv I (bM ∘ j) x (X 1 x) + mvfderiv I (θM ∘ j) x (X 0 x)) = _
  rw [hChain bM hbM 0 x, hChain bM hbM 1 x, hChain θM hθM 0 x, hChain θM hθM 1 x]
  rw [add_comm (surfaceDevelopingDualDerivative κ 1 bM (j x)), hEq₀ _ (hjInt x),
    hEq₁ _ (hjInt x), he x]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_ambientTransport_of_surfaceSolver
