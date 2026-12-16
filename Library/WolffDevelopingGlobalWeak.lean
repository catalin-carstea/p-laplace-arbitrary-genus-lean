import WolffDevelopingPartitionTest
import WolffDevelopingBranchSmooth

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set Function TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Distributions Topology BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M] [SigmaCompactSpace M] [Fintype ι]

/-- Integrate the intrinsic derivative against a single flux with compatible
developing-sheet reads. Product derivatives from the test partition cancel
before integration. -/
theorem developingAtlas_intrinsic_weak_of_chart_tests
    {D : Opens M} {ν : Measure D} (e : ι → OpenPartialHomeomorph M E)
    (hSrc : ∀ i, (e i).source ⊆ (D : Set M))
    (A : DevelopingScalarAtlas ν (fun i => ⟨(e i).target, (e i).open_target⟩))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ (e i).target → (A.read i x : M) = (e i).symm x)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (hsmooth : ∀ i (g : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ g →
      ContDiffOn ℝ ∞ (g ∘ (e i).symm) (e i).target)
    (V : ∀ y : D, TangentSpace I (y : M)) (F : ι → E → E)
    (hFlux : ∀ i, F i =ᵐ[(volume : Measure E).restrict (e i).target]
      fun x => Dκ κ (A.read i x : M) (V (A.read i x)))
    (hInt : ∀ φ : SurfaceCompactSmoothTests (D : Set M),
      Integrable (fun y : D => (show ℝ from Dₘ φ.val (y : M) (V y))) ν)
    (hTest : ∀ i (f : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (∫ x in (e i).target, fderiv ℝ (f : E → ℝ) x (F i x)) = 0)
    (φ : SurfaceCompactSmoothTests (D : Set M)) :
    (∫ y : D, (show ℝ from Dₘ φ.val (y : M) (V y)) ∂ν) = 0 := by
  have hCov : (D : Set M) ⊆ ⋃ i, (e i).source := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (A.covers (mem_univ (⟨x, hx⟩ : D)))
    rw [hPatch] at hi
    exact mem_iUnion_of_mem i hi
  obtain ⟨ρ, f, hgs, hf, hSum, _⟩ :=
    exists_developingPartition_compactTests e hCov κ hκ he hsmooth φ
  let g (i : ι) (x : M) := ρ i x * φ.val x
  let Q (i : ι) (y : D) : ℝ := Dₘ (g i) (y : M) (V y)
  let hg (i : ι) : SurfaceCompactSmoothTests (D : Set M) :=
    ⟨g i, (ρ i).contMDiff.mul φ.property.1, φ.property.2.1.mul_left, (hgs i).trans (hSrc i)⟩
  have hIntegrable (i : ι) : Integrable (Q i) ν := by
    simpa only [Q, hg] using hInt (hg i)
  have hZero (i : ι) : ∫ y, Q i y ∂ν = 0 := by
    have hLoc : Q i = (A.patch i).indicator (Q i) := by
      funext y
      by_cases hy : y ∈ A.patch i
      · exact (indicator_of_mem hy _).symm
      · rw [indicator_of_notMem hy]
        have hOut : (y : M) ∉ tsupport (g i) := fun h => hy ((hPatch i).symm ▸ hgs i h)
        have hLocZero : g i =ᶠ[nhds (y : M)] (fun _ => 0) := by
          filter_upwards [(isClosed_tsupport (f := g i)).isOpen_compl.mem_nhds hOut] with z hz
          by_contra hn
          exact hz (subset_tsupport _ hn)
        change (show ℝ from Dₘ (g i) (y : M) (V y)) = 0
        have hDeriv : Dₘ (g i) (y : M) = Dₘ (fun _ : M => (0 : ℝ)) (y : M) :=
          hLocZero.mfderiv_eq
        rw [mfderiv_const] at hDeriv
        exact congrArg (fun L : TangentSpace I (y : M) →L[ℝ] ℝ => L (V y)) hDeriv
    have hMap :
        (∫ y in A.patch i, Q i y ∂ν) = ∫ x in (e i).target, Q i (A.read i x) := by
      rw [← (A.chartMeasure i).map_eq]
      apply integral_map (A.chartMeasure i).aemeasurable
      rw [(A.chartMeasure i).map_eq]
      exact (hIntegrable i).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hQRead : Q i ∘ A.read i =ᵐ[(volume : Measure E).restrict (e i).target]
        fun x => fderiv ℝ (f i : E → ℝ) x (F i x) := by
      filter_upwards [ae_restrict_mem ((e i).open_target.measurableSet), hFlux i] with x hx hFx
      have hxM : (A.read i x : M) ∈ (e i).source := hRead i x hx ▸ (e i).map_target hx
      have hKx : κ (A.read i x : M) = x := by
        rw [← he i hxM, hRead i x hx, (e i).right_inv hx]
      have hchain := developingBranch_compactTest_mfderiv (e i) κ (he i) (f i).contDiff (hf i)
        hxM ((hκ (A.read i x : M)).mdifferentiableAt (by simp))
      rw [hKx] at hchain
      exact (congrArg (fun L : TangentSpace I (A.read i x : M) →L[ℝ] ℝ =>
        L (V (A.read i x))) hchain).trans (congrArg (fderiv ℝ (f i : E → ℝ) x) hFx.symm)
    calc
      _ = ∫ y, (A.patch i).indicator (Q i) y ∂ν := congrArg _ hLoc
      _ = ∫ y in A.patch i, Q i y ∂ν := integral_indicator (A.measurable_patch i)
      _ = ∫ x in (e i).target, Q i (A.read i x) := hMap
      _ = 0 := (integral_congr_ae hQRead).trans (hTest i (f i))
  have hEq : (fun y : D => (show ℝ from Dₘ φ.val (y : M) (V y))) = fun y => ∑ i, Q i y := by
    funext y
    exact (hSum (y : M) (V y)).symm
  rw [hEq, integral_finsetSum _ (fun i _ => hIntegrable i)]
  exact Finset.sum_eq_zero fun i _ => hZero i

#print axioms developingAtlas_intrinsic_weak_of_chart_tests
end PLaplaceGenus.Wolff
