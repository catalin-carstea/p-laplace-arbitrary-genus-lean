import SurfaceDirichletCompactReadings
import HolderUniformLimit

noncomputable section

set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti Metric
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Topology

namespace PLaplaceGenus.DirichletHolder

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

local notation "D₀" => SurfaceDirichletJets α c
local notation "E" => ChartPlane
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] G

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem exists_surfaceDirichletJet_of_limit
    (w : ℕ → D₀) (V : SurfaceDirichletContinuousReadings c)
    (K : ℝ≥0) (hK : ∀ n, ‖w n‖ ≤ (K : ℝ))
    (hV : Tendsto (fun n => surfaceDirichletContinuousReadingsL c (w n)) atTop (𝓝 V)) :
    ∃ z : D₀, surfaceDirichletContinuousReadingsL c z = V := by
  let B (i : ι) : Set ((c i).coordinateClosure) :=
    {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M}
  let S (i : ι) := (c i).coordinateClosure
  let v (i : ι) (n : ℕ) := ((w n).val i).val
  have hread (i : ι) : Tendsto
      (fun n => ((v i n).1, (v i n).2.1, (v i n).2.2.toBoundedContinuousFunction))
      atTop (𝓝 (V i)) := by
    convert ((continuous_apply i).tendsto V).comp hV using 1
    ext n : 1
    exact (surfaceDirichletContinuousReadingsL_apply c (w n) i).symm
  have hholder (i : ι) : ∃ F : HolderSpace α (S i) H, F.toBoundedContinuousFunction = (V i).2.2 := by
    have hnb (n : ℕ) : ‖(v i n).2.2‖₊ ≤ K := by
      exact_mod_cast (norm_snd_le (v i n).2).trans ((norm_snd_le (v i n)).trans
        ((norm_le_pi_norm (w n).val i).trans (hK n)))
    obtain ⟨F, hF, _⟩ := exists_holderSpace_of_uniformLimit
      (fun n => (v i n).2.2) (V i).2.2
      (fun n => HolderWith.mono (v i n).2.2.holderWith_nnnorm (hnb n))
      ((continuous_snd.comp continuous_snd).tendsto (V i) |>.comp (hread i))
    exact ⟨F, hF⟩
  choose F hF using hholder
  have hjet (i : ι) : ((V i).1, (V i).2.1, F i) ∈
      dirichletGraph (F := ℝ) α (S i) (interior (S i)) (B i) := by
    have hfirst := isClosed_domainDerivativeGraph (Y := ℝ)
      (S i) isOpen_interior interior_subset id uniformContinuous_id
    have hsecond := isClosed_domainDerivativeGraph (Y := G)
      (S i) isOpen_interior interior_subset id uniformContinuous_id
    have ht₁ : Tendsto (fun n => ((v i n).1, (v i n).2.1))
        atTop (𝓝 ((V i).1, (V i).2.1)) :=
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto (V i)).comp (hread i)
    have ht₂ : Tendsto (fun n => ((v i n).2.1, (v i n).2.2.toBoundedContinuousFunction))
        atTop (𝓝 ((V i).2.1, (V i).2.2)) :=
      (continuous_snd.tendsto (V i)).comp (hread i)
    have h₁ := hfirst.mem_of_tendsto ht₁ (Eventually.of_forall fun n => ((w n).val i).property.1)
    have h₂ := hsecond.mem_of_tendsto ht₂ (Eventually.of_forall fun n => ((w n).val i).property.2.1)
    refine ⟨h₁, ?_, fun x hx => ?_⟩
    · change ∀ x ∈ interior (S i), HasFDerivAt (domainRead (S i) (V i).2.1)
        (domainRead (S i) (F i).toBoundedContinuousFunction x) x
      rw [hF i]
      exact h₂
    · have ht := (((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_fst).tendsto
          (V i)).comp (hread i)
      exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
        (Eventually.of_forall fun n => ((w n).val i).property.2.2 x hx)
  let q (i : ι) : dirichletGraph (F := ℝ) α (S i) (interior (S i)) (B i) :=
    ⟨((V i).1, (V i).2.1, F i), hjet i⟩
  have hq : q ∈ SurfaceDirichletJets α c := by
    apply mem_compatibleChartJets_iff.mpr
    intro i j x y hx
    have h₁ := (((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_fst).tendsto
      (V i)).comp (hread i)
    have h₂ := (((BoundedContinuousFunction.evalCLM ℝ y).continuous.comp continuous_fst).tendsto
      (V j)).comp (hread j)
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun n =>
      (mem_compatibleChartJets_iff.mp (w n).property) i j x y hx)
  refine ⟨⟨q, hq⟩, ?_⟩
  funext i
  rw [surfaceDirichletContinuousReadingsL_apply]
  change ((V i).1, (V i).2.1, (F i).toBoundedContinuousFunction) = V i
  rw [hF i]

include hc in
/-- Every sequence of zero-trace jets bounded in the full Hölder norm
has a subsequence converging in all three continuous readings to a
genuine compatible Hölder jet. -/
theorem exists_surfaceDirichletJet_subsequence
    (hα : 0 < α) (w : ℕ → D₀) (K : ℝ≥0) (hK : ∀ n, ‖w n‖ ≤ (K : ℝ)) :
    ∃ (z : D₀) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => surfaceDirichletContinuousReadingsL c (w (φ n))) atTop
        (𝓝 (surfaceDirichletContinuousReadingsL c z)) := by
  let L := surfaceDirichletContinuousReadingsL (α := α) c
  have hL := isCompactOperator_surfaceDirichletContinuousReadingsL c hc hα
  let : NormedSpace ℝ H := ContinuousLinearMap.toNormedSpace
  let : ContinuousConstSMul ℝ (SurfaceDirichletContinuousReadings c) := by
    change ContinuousConstSMul ℝ ((i : ι) → ((c i).coordinateClosure →ᵇ ℝ) ×
      ((c i).coordinateClosure →ᵇ G) × ((c i).coordinateClosure →ᵇ H))
    infer_instance
  obtain ⟨S, hS, hsubset⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := L.toLinearMap) hL (K : ℝ)
  have hin (n : ℕ) : L (w n) ∈ S :=
    hsubset (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hK n)))
  obtain ⟨V, _, φ, hφ, hV⟩ := hS.tendsto_subseq hin
  obtain ⟨z, hz⟩ := exists_surfaceDirichletJet_of_limit c (w ∘ φ) V K (fun n => hK (φ n)) hV
  exact ⟨z, φ, hφ, hz.symm ▸ hV⟩

#print axioms exists_surfaceDirichletJet_subsequence

end PLaplaceGenus.DirichletHolder
