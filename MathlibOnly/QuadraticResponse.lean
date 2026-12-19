module

public import MathlibOnly.SecondResponse

@[expose] public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- The matrix of the differentiated chart flux. It includes the chart volume density. -/
def linearizedFlux (p : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let q := v ⬝ᵥ G⁻¹ *ᵥ v
  let w := G⁻¹ *ᵥ v
  (Real.sqrt G.det * Real.sqrt q ^ (p - 2)) •
    (G⁻¹ + ((p - 2) / q) • vecMulVec w w)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The local quadratic energy density in one chart at the background jet. -/
def quadraticDensity (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (u : LocalJets c p)
    (i : ι) (x : SurfacePlane) (b : Fin 2 → ℝ) : ℝ :=
  let z := ((c i).chart.extend (𝓡∂ 2)).symm x
  let a := WithLp.ofLp (jetGradient (u i) x)
  (ρ i z * σ z) * (b ⬝ᵥ linearizedFlux p.toReal (chartMetric g (c i) x) a *ᵥ b)

/-- A trial quadratic energy requires the chart densities to be integrable. -/
def quadraticValue (density : ι → SurfacePlane → (Fin 2 → ℝ) → ℝ)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (v : LocalJets c s) (e : ℝ) : Prop :=
  (∀ i, Integrable (fun x ↦ density i x (WithLp.ofLp (jetGradient (v i) x)))
    (volume.restrict ((c i).domain : Set SurfacePlane))) ∧
  e = ∑ i, ∫ x in (c i).domain, density i x (WithLp.ofLp (jetGradient (v i) x))

/-- The two quadratic infima for the superquadratic and subquadratic regimes. In the latter
the trial gradients vanish on the critical set of the background. -/
def quadraticInfimum (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (u k : LocalJets c p) (k₂ : LocalJets c 2) : ℝ :=
  let density := quadraticDensity c g σ ρ u
  if 2 < p then
    sInf {e | ∃ v : LocalJets c p, CompatibleJets c v ∧ SameTrace c v k ∧
      quadraticValue c density v e}
  else
    sInf {e | ∃ v : LocalJets c 2, CompatibleJets c v ∧ SameTrace c v k₂ ∧
      (∀ i, ∀ᵐ x ∂volume.restrict ((c i).domain : Set SurfacePlane),
        WithLp.ofLp (jetGradient (u i) x) = 0 → jetGradient (v i) x = 0) ∧
      quadraticValue c density v e}

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The same quadratic form is obtained from the asymmetric Taylor remainder and the
symmetric second difference of the reduced energy. -/
def Theorem122
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty) (_hp : 1 < p) (_hpTop : p ≠ ⊤) (_hp₂ : p ≠ 2)
    (g : SurfaceMetric M) (σ : M → ℝ) (_hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ)
    (_hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (_hρ : ρ.IsSubordinate (fun i ↦ (c i).source))
    (F : M → ℝ) (_hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (z u : LocalJets c p)
    (_hz : CompatibleJets c z ∧ Represents c z F) (_hu : CompatibleJets c u ∧ SameTrace c u z)
    (_humin : ∀ w : LocalJets c p, CompatibleJets c w → SameTrace c w z →
      bulkEnergy c g σ ρ u ≤ bulkEnergy c g σ ρ w)
    (Γ : Set M) (_hΓbd : Γ ⊆ (𝓡∂ 2).boundary M) (_hΓne : Γ.Nonempty)
    (_hΓopen : IsOpen (Subtype.val ⁻¹' Γ : Set ((𝓡∂ 2).boundary M)))
    (W : Set M) (_hW : IsOpen W) (_hΓW : Γ ⊆ W) (δ : ℝ) (_hδ : 0 < δ)
    (_hcollar : ∀ i, ∀ᵐ x ∂volume.restrict ((c i).domain : Set SurfacePlane),
      ((c i).chart.extend (𝓡∂ 2)).symm x ∈ W →
        let a := WithLp.ofLp (jetGradient (u i) x)
        δ ^ 2 ≤ a ⬝ᵥ (chartMetric g (c i) x)⁻¹ *ᵥ a)
    (K : M → ℝ) (_hK : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ K) (_hKW : tsupport K ⊆ W)
    (_hKΓ : tsupport (fun y : (𝓡∂ 2).boundary M ↦ K y) ⊆ Subtype.val ⁻¹' Γ)
    (zK : LocalJets c p) (_hzK : CompatibleJets c zK ∧ Represents c zK K)
    (zK₂ : LocalJets c 2) (_hzK₂ : CompatibleJets c zK₂ ∧ Represents c zK₂ K) : Prop :=
  let E := reducedEnergy (p := p) c g σ ρ
  let slope := deriv (fun t : ℝ ↦ E (z + t • zK)) 0
  let Q := quadraticInfimum c g σ ρ u zK zK₂
  Tendsto (fun t : ℝ ↦ 2 / t ^ 2 * (E (z + t • zK) - E z - t * slope)) (𝓝[≠] 0) (𝓝 Q) ∧
    Tendsto (secondQuotient c g σ ρ z zK) (𝓝[≠] 0) (𝓝 Q)

end PLaplaceGenus.MathlibOnly
