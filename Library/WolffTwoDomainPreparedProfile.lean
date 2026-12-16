import WolffReferenceDevelopingWindows
import WolffPreparedProfileData

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Prepare the same ambient profile on one compact union of buffers
for the forcing and larger inverse regions. -/
theorem exists_twoDomain_preparedProfile
    {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (heInt : ∀ i, (e i).source ⊆ (HS).interior M)
    {D₁ D₂ G : Set M} (hG : ∀ i, (e i).source ⊆ G)
    (R₁ : ReferenceDevelopingWindows c e D₁ D₂) (R₂ : ReferenceDevelopingWindows c e D₂ G)
    (a : M → P) (ha : ContMDiff HS 𝓘(ℝ,P) ∞ a)
    (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (ℓ : P → Fin 2 → ℝ)
    (J : E → E) (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ) (hV : ContDiff ℝ ∞ V)
    (hV₀ : ∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t))
    (hVper : ∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p))
    (hFrame : ∀ i x, x ∈ G →
      mfderiv HS 𝓘(ℝ,P) a x (surfaceDevelopingDualVector κ i x) = Y i (a x))
    (hLog : ∀ i x, x ∈ G →
      surfaceDevelopingDualDerivative κ i (Real.log ∘ γ) x = ℓ (a x) i)
    (N : ℕ)
    (hZero : ∀ x ∈ G, ∀ s n, n ≤ N → iteratedDeriv n (fun h =>
      jointProfileResidual p J ℓ (profileProductDirections Y) (V.curry h) (h,a x,s)) 0 = 0) :
    Nonempty (∀ i, PreparedProfileData hp (e i) (R₁.L₁ i ∪ R₂.L₁ i) a γ J b θ V N) := by
  have hK (i : ι) : IsCompact (R₁.L₁ i ∪ R₂.L₁ i) :=
    (R₁.developing_buffers i).2.1.union (R₂.developing_buffers i).2.1
  have hT (i : ι) : R₁.L₁ i ∪ R₂.L₁ i ⊆ (e i).target :=
    union_subset (R₁.developing_buffers i).2.2.2.2.2 (R₂.developing_buffers i).2.2.2.2.2
  exact exists_preparedProfileData_family hp c hc hCov κ hκ hImm e he heInt
    (fun i => R₁.L₁ i ∪ R₂.L₁ i) hK hT a ha γ hγ hγpos Y hY ℓ J b θ V hb hθ
    hV hV₀ hVper hG hFrame hLog N hZero

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_twoDomain_preparedProfile
