import WolffAmbientTransport
import WolffAmbientLogConductivity
import SurfaceDevelopingOrientedAtlas
import Proof.WolffModulationCancellation
import Proof.WolffActualResidualCancellation

noncomputable section
open Filter Function Set Bundle TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart DirichletHolder

local notation "E" => ChartPlane
local notation "SB" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IE" => 𝓘(ℝ, E)

variable {M N H Q P : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace H]
  {I : ModelWithCorners ℝ Q H} [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

local notation "IP" => 𝓘(ℝ, P)

/-- Solve the full finite modulation recursion from the genuine
compact-surface Poisson solver. The residual cancellation is read in
the coframe of the same developing immersion on the protected interior. -/
theorem exists_ambientRecursiveProfile_of_surface {p : ℝ} (hp : 1 < p)
    (κ : M → E) (hκ : ContMDiff SB IE ∞ κ) (hImm : ∀ x, Injective (mfderiv SB IE κ x))
    {anchor : M} (hanchor : (SB).IsBoundaryPoint anchor)
    (j : N → M) (hj : ContMDiff I SB ∞ j) (hjInt : ∀ x, j x ∈ (SB).interior M)
    (e : SmoothEmbedding I IP ∞ N P) (v : M → P)
    (hv : ContMDiff SB IP ∞ v) (he : ∀ x, e x = v (j x))
    (γ : N → ℝ) (hγ : ContMDiff I IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    {K : Set N} (hK : IsCompact K)
    (X : (i : Fin 2) → (x : N) → TangentSpace I x)
    (hX : ∀ i x, mfderiv I IE (κ ∘ j) x (X i x) = EuclideanSpace.basisFun (Fin 2) ℝ i)
    (hXs : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x,X i x⟩ : TangentBundle I N)))
    (n : ℕ) :
    ∃ (Y : Fin 2 → P → P) (ℓ : P → Fin 2 → ℝ) (J : E → E) (b θ : ℝ × P → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) ∧ ContDiff ℝ (⊤ : ℕ∞) ℓ ∧
      ContDiff ℝ (⊤ : ℕ∞) J ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
      (∀ i x, x ∈ K → Y i (e x) = mvfderiv I e x (X i x)) ∧
      (∀ x ∈ K, ∀ i, ℓ (e x) i = mvfderiv I (Real.log ∘ γ) x (X i x)) ∧
      (∀ᶠ t : ℝ in 𝓝 0, ∀ q s,
        J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p) ∧
      let d := profileProductDirections Y
      let V := parametricComplementaryProfile hp J ℓ d b θ n
      let F := parametricProfileResidual p J ℓ d V
      ContDiff ℝ (⊤ : ℕ∞) V ∧
      (∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p)) ∧
      (∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t)) ∧
      ∀ x ∈ interior K, ∀ s i, i ≤ n →
        iteratedDeriv i (fun h => F (h,h,e x,s)) 0 = 0 := by
  obtain ⟨Y,hY,_,hYr⟩ := exists_ambientCoframe_of_embedding e hK X hXs
  obtain ⟨ℓ,hℓ,hℓr⟩ := exists_ambientLogConductivity_of_embedding e hK γ hγ hγpos X hXs
  have hSolve := exists_ambientTransport_of_surfaceSolver κ hκ hImm j hj hjInt e v hv he
    hK X hX Y hYr (exists_surfaceDevelopingTransport_interior_of_immersion κ hκ hImm hanchor)
  obtain ⟨J,b,θ,hJ,hb,hθ,hNear,hCancel⟩ :=
    exists_modulations_cancel_projected_residual hp ℓ hℓ Y hY hSolve n n
  let d := profileProductDirections Y
  have hd := profileProductDirections_smooth Y hY
  have hdper := profileProductDirections_periodic Y (period p)
  obtain ⟨hV,hVper⟩ := parametricComplementaryProfile_regular hp J hJ ℓ hℓ d hd hdper b θ hb hθ n
  refine ⟨Y,ℓ,J,b,θ,hY,hℓ,hJ,hb,hθ,hYr,hℓr,hNear,hV,hVper,
    parametricComplementaryProfile_wavelength_zero hp J ℓ d b θ n,?_⟩
  intro x hx
  exact iteratedDeriv_parametricResidual_diagonal_eq_zero hp J hJ ℓ hℓ Y hY b θ hb hθ n
    (e x) hNear (fun i k hk => hCancel (e x) ⟨x,hx,rfl⟩ i k (hk.trans (Nat.le_succ n)))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_ambientRecursiveProfile_of_surface
