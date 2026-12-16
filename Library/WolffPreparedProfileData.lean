import WolffPreparedProfileSheet

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The same profile, conductivity and slow modulation on one protected
developing sheet, kept together for the forcing and inverse estimates. -/
structure PreparedProfileData
    {p : ℝ} (hp : 1 < p) (e : OpenPartialHomeomorph M E) (K : Set E)
    (a : M → P) (γ : M → ℝ) (J : E → E)
    (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (N : ℕ) where
  support : Set E
  B : ℝ × E → ℝ
  Θ : ℝ × E → ℝ
  W : ℝ × (ℝ × (E × ℝ)) → ℝ
  Γ : E → ℝ
  compact_support : IsCompact support
  support_in_target : support ⊆ e.target
  smooth_B : ContDiff ℝ (⊤ : ℕ∞) B
  smooth_Θ : ContDiff ℝ (⊤ : ℕ∞) Θ
  smooth_W : ContDiff ℝ (⊤ : ℕ∞) W
  smooth_Γ : ContDiff ℝ ∞ Γ
  positive_Γ : ∀ x, 0 < Γ x
  smooth_log : ContDiff ℝ ∞ (wolffDevelopedLogConductivity Γ)
  zero_off_support : ∀ t q, q ∉ support → B (t,q) = 0 ∧ Θ (t,q) = 0
  leading : ∀ t, (W.curry t).curry 0 = modulatedLeadingProfile hp (B.curry t) (Θ.curry t)
  periodic : ∀ t h q, Periodic (fun s => W (t,h,q,s)) (period p)
  slow_germs : ∀ z : ℝ × E, z.2 ∈ K →
    (B =ᶠ[𝓝 z] fun w => b (w.1,a (e.symm w.2))) ∧
    (Θ =ᶠ[𝓝 z] fun w => θ (w.1,a (e.symm w.2)))
  profile_germ : ∀ z : ℝ × (ℝ × (E × ℝ)), z.2.2.1 ∈ K →
    W =ᶠ[𝓝 z] fun w => V (w.1,w.2.1,a (e.symm w.2.2.1),w.2.2.2)
  weight_germ : ∀ q ∈ K, Γ =ᶠ[𝓝 q] γ ∘ e.symm
  residual : ∀ q ∈ K, ∀ s n, n ≤ N → iteratedDeriv n (fun h =>
    jointProfileResidual p J (wolffDevelopedLogConductivity Γ)
      wolffDevelopedProfileDirection (W.curry h) (h,q,s)) 0 = 0

/-- Build the protected profile data on all actual sheets, using the same
ambient recursion and conductivity throughout. -/
theorem exists_preparedProfileData_family
    {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (heInt : ∀ i, (e i).source ⊆ (HS).interior M)
    (K : ι → Set E) (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ (e i).target)
    (a : M → P) (ha : ContMDiff HS 𝓘(ℝ,P) ∞ a)
    (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (ℓ : P → Fin 2 → ℝ)
    (J : E → E) (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV₀ : ∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t))
    (hVper : ∀ t h x, Periodic (fun s => V (t,h,x,s)) (period p))
    {G : Set M} (hS : ∀ i, (e i).source ⊆ G)
    (hFrame : ∀ i x, x ∈ G →
      mfderiv HS 𝓘(ℝ,P) a x (surfaceDevelopingDualVector κ i x) = Y i (a x))
    (hLog : ∀ i x, x ∈ G →
      surfaceDevelopingDualDerivative κ i (Real.log ∘ γ) x = ℓ (a x) i)
    (N : ℕ)
    (hZero : ∀ x ∈ G, ∀ s n, n ≤ N →
      iteratedDeriv n (fun h =>
        jointProfileResidual p J ℓ (profileProductDirections Y) (V.curry h) (h,a x,s)) 0 = 0) :
    Nonempty (∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N) := by
  classical
  have hData (i : ι) : Nonempty (PreparedProfileData hp (e i) (K i) a γ J b θ V N) := by
    obtain ⟨L,B,Θ,W,Γ,hL,hLT,hB,hΘ,hW,hΓ,hΓpos,hΓlog,hSupp,hW₀,hPer,hSlow,hProfile,hWeight,hResidual⟩ :=
      exists_preparedProfileSheet hp c hc hCov κ hκ hImm (e i) (he i) (heInt i) (hK i) (hKT i)
        a ha γ hγ hγpos Y hY ℓ J b θ V hb hθ hV hV₀ hVper
        (fun k x hx => hFrame k x (hS i hx)) (fun k x hx => hLog k x (hS i hx)) N
        (fun x hx => hZero x (hS i hx))
    refine ⟨⟨L,B,Θ,W,Γ,hL,hLT,hB,hΘ,hW,hΓ,hΓpos,hΓlog,?_,hW₀,hPer,
      hSlow,hProfile,hWeight,hResidual⟩⟩
    intro t q hq
    constructor
    · by_contra hn
      exact hq (hSupp t (Or.inl (subset_tsupport (f := B.curry t) hn)))
    · by_contra hn
      exact hq (hSupp t (Or.inr (subset_tsupport (f := Θ.curry t) hn)))
  exact ⟨fun i => (hData i).some⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedProfileData_family
