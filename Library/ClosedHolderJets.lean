import Proof.FoundationSupplement.TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license.
Adapted from TauCeti.Analysis.Calculus.UniformLimitsDeriv,
revision 4d91513e4d30746eb1fa96658c18e051c772e55e.
Here the fields live on a closed domain and the derivative is imposed only
on an open subset of that domain, as needed for a ball Dirichlet space.
-/

open Set Filter Topology
open scoped BoundedContinuousFunction
namespace PLaplaceGenus.DirichletHolder

/-- Read a field on a domain as an ordinary function. Its arbitrary zero
extension is used only at points interior to the domain. -/
def domainRead {X Y : Type*} [Zero Y] (s : Set X) (f : s → Y) (x : X) : Y := by
  classical
  exact if hx : x ∈ s then f ⟨x, hx⟩ else 0

@[simp] theorem domainRead_of_mem {X Y : Type*} [Zero Y] (s : Set X)
    (f : s → Y) {x : X} (hx : x ∈ s) : domainRead s f x = f ⟨x, hx⟩ := by
  classical
  simp [domainRead, hx]

@[simp] theorem domainRead_zero {X Y : Type*} [Zero Y] (s : Set X) :
    domainRead s (0 : s → Y) = 0 := by
  classical
  funext x
  simp [domainRead]

@[simp] theorem domainRead_add {X Y : Type*} [AddZeroClass Y] (s : Set X)
    (f g : s → Y) : domainRead s (f + g) = domainRead s f + domainRead s g := by
  classical
  funext x
  by_cases hx : x ∈ s <;> simp [domainRead, hx]

@[simp] theorem domainRead_smul {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (s : Set X) (c : ℝ) (f : s → Y) :
    domainRead s (c • f) = c • domainRead s f := by
  classical
  funext x
  by_cases hx : x ∈ s <;> simp [domainRead, hx]

theorem tendstoUniformlyOn_domainRead {X Y A : Type*} [Zero Y] [UniformSpace Y]
    {s t : Set X} (hts : t ⊆ s) {l : Filter A} {f : A → s → Y} {g : s → Y}
    (h : TendstoUniformly f g l) :
    TendstoUniformlyOn (fun a => domainRead s (f a)) (domainRead s g) l t := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  convert h.comp (fun x : t => ⟨x.val, hts x.property⟩) using 1
  · funext n x
    exact domainRead_of_mem s (f n) (hts x.property)
  · funext x
    exact domainRead_of_mem s g (hts x.property)

/-- The derivative constraint on the interior of a domain is closed for
uniformly converging value and derivative fields on the whole domain. -/
theorem isClosed_domainDerivativeGraph {E Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : Set E) {U : Set E} (hU : IsOpen U) (hUs : U ⊆ s)
    (L : Z → E →L[ℝ] Y) (hL : UniformContinuous L) :
    IsClosed {J : (s →ᵇ Y) × (s →ᵇ Z) | ∀ x ∈ U,
      HasFDerivAt (domainRead s J.1) (L (domainRead s J.2 x)) x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro J j hJ hjlim x hx
  have hv := tendstoUniformlyOn_domainRead hUs
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto j).comp hjlim))
  have hd := tendstoUniformlyOn_domainRead hUs
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_snd.tendsto j).comp hjlim))
  exact hasFDerivAt_of_tendstoUniformlyOn hU (hL.comp_tendstoUniformlyOn hd)
    (fun n y hy => hJ n y hy) (fun y hy => hv.tendsto_at hy) hx

end PLaplaceGenus.DirichletHolder

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license.
The derivative-graph construction is adapted by actual /root from
TauCeti.Analysis.Holder.One and TauCeti.Analysis.Holder.Two,
revision 4d91513e4d30746eb1fa96658c18e051c772e55e,
for fields on a closed domain and derivatives on its open interior.
-/





/- A complete space of C2-alpha fields on a closed domain with zero
boundary values. Derivative identities are required only on the open
interior; no extension theorem across the boundary is assumed. -/
open Set Filter Topology
open scoped BoundedContinuousFunction NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PLaplaceGenus.DirichletHolder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := F)
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] F)

/-- The closed-domain value, first derivative and Holder Hessian fields. -/
abbrev DomainJet (α : ℝ≥0) (s : Set E) :=
  (s →ᵇ F) × (s →ᵇ (E →L[ℝ] F)) × TauCeti.HolderSpace α s (E →L[ℝ] E →L[ℝ] F)

instance normedAddCommGroup_domainJet (α : ℝ≥0) (s : Set E) :
    NormedAddCommGroup (DomainJet (F := F) α s) := inferInstanceAs
      (NormedAddCommGroup ((s →ᵇ F) × (s →ᵇ (E →L[ℝ] F)) ×
        TauCeti.HolderSpace α s (E →L[ℝ] E →L[ℝ] F)))

/-- Compatibility of the actual derivatives on U and zero trace on B. -/
def dirichletGraph (α : ℝ≥0) (s U : Set E) (B : Set s) :
    Submodule ℝ (DomainJet (F := F) α s) where
  carrier := {J | (∀ x ∈ U, HasFDerivAt (domainRead s J.1) (domainRead s J.2.1 x) x) ∧
    (∀ x ∈ U, HasFDerivAt (domainRead s J.2.1)
      (domainRead s J.2.2.toBoundedContinuousFunction x) x) ∧
    ∀ x ∈ B, J.1 x = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simpa using hasFDerivAt_zero (𝕜 := ℝ) (F := F) x
    · intro x hx
      simpa using hasFDerivAt_zero (𝕜 := ℝ) (F := E →L[ℝ] F) x
    · simp
  add_mem' := by
    intro J K hJ hK
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simpa using (hJ.1 x hx).add (hK.1 x hx)
    · intro x hx
      simpa using (hJ.2.1 x hx).add (hK.2.1 x hx)
    · intro x hx
      change J.1 x + K.1 x = 0
      rw [hJ.2.2 x hx, hK.2.2 x hx, add_zero]
  smul_mem' := by
    intro c J hJ
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simpa using (hJ.1 x hx).const_smul c
    · intro x hx
      convert (hJ.2.1 x hx).const_smul c using 1
      · funext y
        classical
        by_cases hy : y ∈ s <;> simp [domainRead, hy]
      · classical
        by_cases hy : x ∈ s <;> simp [domainRead, hy]
    · intro x hx
      change c • J.1 x = 0
      rw [hJ.2.2 x hx, smul_zero]

instance normedAddCommGroup_dirichletGraph (α : ℝ≥0) (s U : Set E) (B : Set s) :
    NormedAddCommGroup (dirichletGraph (F := F) α s U B) := by
  unfold dirichletGraph
  infer_instance

instance normedSpace_dirichletGraph (α : ℝ≥0) (s U : Set E) (B : Set s) :
    NormedSpace ℝ (dirichletGraph (F := F) α s U B) := by
  unfold dirichletGraph
  infer_instance

/-- Uniform limits preserve both derivative identities and the trace. -/
theorem isClosed_dirichletGraph (α : ℝ≥0) (s : Set E) {U : Set E}
    (hU : IsOpen U) (hUs : U ⊆ s) (B : Set s) :
    IsClosed (dirichletGraph (F := F) α s U B : Set (DomainJet (F := F) α s)) := by
  have hfirst : Continuous (fun J : DomainJet (F := F) α s => (J.1, J.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hsecond : Continuous (fun J : DomainJet (F := F) α s =>
      (J.2.1, J.2.2.toBoundedContinuousFunction)) :=
    (continuous_fst.comp continuous_snd).prodMk (by
      simpa only [Function.comp_def, TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply] using
      (TauCeti.HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp
        (continuous_snd.comp continuous_snd)))
  have h1 := (isClosed_domainDerivativeGraph (Y := F) s hU hUs id uniformContinuous_id).preimage hfirst
  have h2 := (isClosed_domainDerivativeGraph (Y := E →L[ℝ] F) s hU hUs
    id uniformContinuous_id).preimage hsecond
  have h0 : IsClosed {J : DomainJet (F := F) α s | ∀ x ∈ B, J.1 x = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_fst)
        continuous_const
  exact h1.inter (h2.inter h0)

/-- The graph is Banach for Banach-valued fields. -/
instance completeSpace_dirichletGraph [CompleteSpace F] (α : ℝ≥0) (s : Set E)
    {U : Set E} [hU : Fact (IsOpen U)] [hUs : Fact (U ⊆ s)] (B : Set s) :
    CompleteSpace (dirichletGraph (F := F) α s U B) :=
  (isClosed_dirichletGraph α s hU.out hUs.out B).completeSpace_coe

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A field is continuous on its original domain despite the arbitrary
choice of its values outside that domain. -/
theorem continuousOn_domainRead (s : Set E) (f : s →ᵇ F) :
    ContinuousOn (domainRead s f) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : s.domRestrict (domainRead s f) = (f : s → F) := by
    funext x
    exact domainRead_of_mem s f x.property
  rw [heq]
  exact f.continuous

/-- The graph imposes actual C2 regularity on the open interior. -/
theorem dirichletGraph_contDiffOn (α : ℝ≥0) (s : Set E) {U : Set E}
    (hU : IsOpen U) (hUs : U ⊆ s) (B : Set s)
    (J : dirichletGraph (F := F) α s U B) :
    ContDiffOn ℝ 2 (domainRead s J.val.1) U := by
  have hfirst : ContDiffOn ℝ 1 (domainRead s J.val.2.1) U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
    refine ⟨by simp, domainRead s J.val.2.2.toBoundedContinuousFunction, ?_, ?_⟩
    · rw [contDiffOn_zero]
      exact (continuousOn_domainRead s _).mono hUs
    · intro x hx
      exact (J.property.2.1 x hx).hasFDerivWithinAt
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
  refine ⟨by simp, domainRead s J.val.2.1, hfirst, ?_⟩
  intro x hx
  exact (J.property.1 x hx).hasFDerivWithinAt

/-- The first derivative is the stored field at every interior point. -/
theorem dirichletGraph_fderiv (α : ℝ≥0) (s U : Set E) (B : Set s)
    (J : dirichletGraph (F := F) α s U B) {x : E} (hx : x ∈ U) :
    fderiv ℝ (domainRead s J.val.1) x = domainRead s J.val.2.1 x :=
  (J.property.1 x hx).fderiv

/-- The Hessian of the actual value function agrees with the stored
Holder Hessian; it is not a separately chosen formal jet. -/
theorem dirichletGraph_secondFDeriv (α : ℝ≥0) (s : Set E) {U : Set E}
    (hU : IsOpen U) (B : Set s) (J : dirichletGraph (F := F) α s U B)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ (domainRead s J.val.1)) x =
      domainRead s J.val.2.2.toBoundedContinuousFunction x := by
  have heq : fderiv ℝ (domainRead s J.val.1) =ᶠ[𝓝 x] domainRead s J.val.2.1 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact dirichletGraph_fderiv α s U B J hy
  exact ((J.property.2.1 x hx).congr_of_eventuallyEq heq).fderiv

end PLaplaceGenus.DirichletHolder

/- The complete zero-boundary ball space has the actual derivatives and
max-type C2-alpha bound used by the selected local Schauder input. -/
open Set Metric Filter Topology
open scoped NNReal ContDiff BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
namespace PLaplaceGenus.DirichletHolder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The unit-ball C2-alpha space with actual zero Dirichlet values. -/
abbrev BallSpace (α : ℝ≥0) (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  dirichletGraph (F := F) α (closedBall (0 : E) 1) (ball 0 1)
    {x | (x : E) ∈ sphere 0 1}

instance completeSpace_ballSpace [CompleteSpace F] (α : ℝ≥0) :
    CompleteSpace (BallSpace α E F) :=
  (isClosed_dirichletGraph α (closedBall (0 : E) 1) isOpen_ball ball_subset_closedBall
    {x | (x : E) ∈ sphere 0 1}).completeSpace_coe

/-- The ordinary function represented by a ball jet. -/
def ballValue {α : ℝ≥0} (J : BallSpace α E F) : E → F :=
  domainRead (closedBall 0 1) J.val.1

theorem ballValue_continuousOn {α : ℝ≥0} (J : BallSpace α E F) :
    ContinuousOn (ballValue J) (closedBall 0 1) := continuousOn_domainRead _ _

theorem ballValue_zero_boundary {α : ℝ≥0} (J : BallSpace α E F) :
    EqOn (ballValue J) 0 (sphere 0 1) := by
  intro x hx
  rw [ballValue, domainRead_of_mem _ _ (sphere_subset_closedBall hx)]
  exact J.property.2.2 ⟨x, sphere_subset_closedBall hx⟩ hx

theorem ballValue_contDiffOn {α : ℝ≥0} (J : BallSpace α E F) :
    ContDiffOn ℝ 2 (ballValue J) (ball 0 1) :=
  dirichletGraph_contDiffOn α _ isOpen_ball ball_subset_closedBall _ J

theorem ballValue_fderiv {α : ℝ≥0} (J : BallSpace α E F) {x : E} (hx : x ∈ ball 0 1) :
    fderiv ℝ (ballValue J) x = J.val.2.1 ⟨x, ball_subset_closedBall hx⟩ := by
  rw [ballValue, dirichletGraph_fderiv α _ _ _ J hx,
    domainRead_of_mem _ _ (ball_subset_closedBall hx)]

theorem ballValue_secondFDeriv {α : ℝ≥0} (J : BallSpace α E F) {x : E}
    (hx : x ∈ ball 0 1) :
    fderiv ℝ (fderiv ℝ (ballValue J)) x = J.val.2.2 ⟨x, ball_subset_closedBall hx⟩ := by
  rw [ballValue, dirichletGraph_secondFDeriv α _ isOpen_ball _ J hx,
    domainRead_of_mem _ _ (ball_subset_closedBall hx),
    TauCeti.HolderSpace.toBoundedContinuousFunction_apply]

/-- The inherited jet norm bounds the value field. -/
theorem norm_value_le {α : ℝ≥0} (J : BallSpace α E F) : ‖J.val.1‖ ≤ ‖J‖ :=
  norm_fst_le J.val

/-- The inherited jet norm bounds the first derivative field. -/
theorem norm_first_le {α : ℝ≥0} (J : BallSpace α E F) : ‖J.val.2.1‖ ≤ ‖J‖ :=
  (norm_fst_le J.val.2).trans (norm_snd_le J.val)

/-- The inherited jet norm bounds the full Holder norm of the Hessian. -/
theorem norm_second_le {α : ℝ≥0} (J : BallSpace α E F) : ‖J.val.2.2‖ ≤ ‖J‖ :=
  (norm_snd_le J.val.2).trans (norm_snd_le J.val)

end PLaplaceGenus.DirichletHolder

open Set Metric
open scoped BoundedContinuousFunction NNReal

namespace PLaplaceGenus.DirichletHolder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The jet remains complete with derivatives imposed on the whole interior. -/
instance completeSpace_interiorGraph [CompleteSpace F] (α : ℝ≥0) (s : Set E) (B : Set s) :
    CompleteSpace (dirichletGraph (F := F) α s (interior s) B) :=
  (isClosed_dirichletGraph α s isOpen_interior interior_subset B).completeSpace_coe

/-- On a domain with dense interior derivative data are determined by the value. -/
theorem dirichletGraph_injective_value {α : ℝ≥0} {s U : Set E} {B : Set s}
    (hU : IsOpen U) (hUs : U ⊆ s) (hsU : s ⊆ closure U) :
    Function.Injective (fun J : dirichletGraph (F := F) α s U B => J.val.1) := by
  intro J K hval
  change J.val.1 = K.val.1 at hval
  have hfirst : EqOn (domainRead s J.val.2.1) (domainRead s K.val.2.1) U := by
    intro x hx
    rw [← dirichletGraph_fderiv α s U B J hx, ← dirichletGraph_fderiv α s U B K hx, hval]
  have hsecond : EqOn (domainRead s J.val.2.2.toBoundedContinuousFunction)
      (domainRead s K.val.2.2.toBoundedContinuousFunction) U := by
    intro x hx
    rw [← dirichletGraph_secondFDeriv α s hU B J hx,
      ← dirichletGraph_secondFDeriv α s hU B K hx, hval]
  have hfirstClosed := hfirst.of_subset_closure (continuousOn_domainRead s J.val.2.1)
    (continuousOn_domainRead s K.val.2.1) hUs hsU
  have hsecondClosed := hsecond.of_subset_closure
    (continuousOn_domainRead s J.val.2.2.toBoundedContinuousFunction)
    (continuousOn_domainRead s K.val.2.2.toBoundedContinuousFunction) hUs hsU
  apply Subtype.ext
  refine Prod.ext hval (Prod.ext ?_ ?_)
  · apply BoundedContinuousFunction.ext
    intro x
    simpa only [domainRead_of_mem _ _ x.property] using hfirstClosed x.property
  · apply TauCeti.HolderSpace.ext
    intro x
    simpa only [domainRead_of_mem _ _ x.property,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply] using hsecondClosed x.property

/-- In particular a unit-ball jet is determined by its represented function. -/
theorem ballValue_injective {α : ℝ≥0} :
    Function.Injective (ballValue (α := α) (E := E) (F := F)) := by
  intro J K h
  apply dirichletGraph_injective_value isOpen_ball ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero])
  apply BoundedContinuousFunction.ext
  intro x
  simpa only [ballValue, domainRead_of_mem _ _ x.property] using congrFun h x.val

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.isClosed_dirichletGraph
#print axioms PLaplaceGenus.DirichletHolder.dirichletGraph_injective_value
#print axioms PLaplaceGenus.DirichletHolder.ballValue_contDiffOn
