import WolffAmbientRecursiveProfile
import WolffSlowGeometryRead

noncomputable section

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

open Function Filter Set Bundle Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {S N H Q P : Type*} [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [PreconnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold I ∞ S] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace H]
  {IN : ModelWithCorners ℝ Q H} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

local notation "IP" => 𝓘(ℝ,P)

/-- Read the finite transport and cell recursion on the protected
carrier in its developing coframe and conductivity. -/
theorem exists_ambientRecursiveProfile_on_carrier {p : ℝ} (hp : 1 < p)
    (κ : S → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    {anchor : S} (hanchor : (I).IsBoundaryPoint anchor)
    (j : N → S) (hj : ContMDiff IN I ∞ j) (hjInt : ∀ x, j x ∈ (I).interior S)
    (e : SmoothEmbedding IN IP ∞ N P) (a : S → P)
    (ha : ContMDiff I IP ∞ a) (he : ∀ x, e x = a (j x))
    (γ : S → ℝ) (hγ : ContMDiff I IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    {K : Set N} (hK : IsCompact K)
    (X : (i : Fin 2) → (x : N) → TangentSpace IN x)
    (hX : ∀ i x, mfderiv IN IE (κ ∘ j) x (X i x) = EuclideanSpace.basisFun (Fin 2) ℝ i)
    (hXs : ∀ i, ContMDiff IN IN.tangent ∞ (fun x => (⟨x,X i x⟩ : TangentBundle IN N)))
    (n : ℕ) :
    ∃ (Y : Fin 2 → P → P) (ℓ : P → Fin 2 → ℝ) (J : E → E) (b θ : ℝ × P → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) ∧ ContDiff ℝ (⊤ : ℕ∞) ℓ ∧
      ContDiff ℝ (⊤ : ℕ∞) J ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
      (∀ᶠ t : ℝ in 𝓝 0, ∀ q s,
        J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p) ∧
      (∀ i x, x ∈ j '' K →
        mfderiv I IP a x (surfaceDevelopingDualVector κ i x) = Y i (a x)) ∧
      (∀ i x, x ∈ j '' K →
        surfaceDevelopingDualDerivative κ i (Real.log ∘ γ) x = ℓ (a x) i) ∧
      let V := parametricComplementaryProfile hp J ℓ (profileProductDirections Y) b θ n
      ContDiff ℝ (⊤ : ℕ∞) V ∧
      (∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p)) ∧
      (∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t)) ∧
      ∀ x ∈ j '' interior K, ∀ s k, k ≤ n →
        iteratedDeriv k (fun h => jointProfileResidual p J ℓ (profileProductDirections Y)
          (V.curry h) (h,a x,s)) 0 = 0 := by
  obtain ⟨Y,ℓ,J,b,θ,hY,hℓ,hJ,hb,hθ,hYr,hℓr,hNear,hV,hVp,hV₀,hZero⟩ :=
    exists_ambientRecursiveProfile_of_surface hp κ hκ hImm hanchor j hj hjInt e a ha he
      (γ ∘ j) (hγ.comp hj) (fun x => hγpos (j x)) hK X hX hXs n
  refine ⟨Y,ℓ,J,b,θ,hY,hℓ,hJ,hb,hθ,hNear,?_,?_,hV,hVp,hV₀,?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    rw [← he x,hYr i x hx]
    exact mfderiv_developingDualVector_eq_mvfderiv_lift κ hκ hImm j hj
      a ha e (funext he) x i (X i x) (hX i x)
  · have hlog : ContMDiff I IR ∞ (Real.log ∘ γ) := by
      intro x
      exact ((Real.contDiffAt_log.mpr (hγpos x).ne').contMDiffAt).comp x hγ.contMDiffAt
    rintro i _ ⟨x,hx,rfl⟩
    rw [← he x,hℓr x hx i]
    exact mfderiv_developingDualVector_eq_mvfderiv_lift κ hκ hImm j hj
      (Real.log ∘ γ) hlog (Real.log ∘ (γ ∘ j)) rfl x i (X i x) (hX i x)
  · rintro _ ⟨x,hx,rfl⟩ s k hk
    rw [← he x]
    exact hZero x hx s k hk

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_ambientRecursiveProfile_on_carrier
