import WolffIntrinsicAmbientSolution
import Proof.Glue.Theorem12Bridge
import Proof.Glue.ImmersionConformal

/-! Theorem 1.2 against the corrected statement (`Reference12Fix.lean`). -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- **Theorem 1.2.**  For every `1 < p < ∞`, smooth metric `g` and smooth positive weight `σ`
there are a larger smooth surface `N` without boundary, a smooth embedding `j : M → N`, an open
neighbourhood `U` of `j(M)`, smooth extensions `G, S` of `g, σ` to `U` (with `S > 0`) and a
smooth real `u` on `U` with nowhere vanishing differential which solves
`div_G (S |du|_G^{p-2} ∇_G u) = 0` classically in every chart of `U` (the divergence form
`∂_k (S √det G |du|^{p-2} G^{kl} ∂_l u) = 0`), and `inf_M |d(u ∘ j)|_g > 0`. -/
theorem Glue.theorem_1_2
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ} (hp : 1 < p)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace SurfacePlane N)
      (_ : IsManifold (𝓡 2) ∞ N) (j : M → N),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j ∧ Topology.IsEmbedding j ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) j x)) ∧
      ∃ (U : Opens N) (hU : range j ⊆ U)
        (G : ContMDiffRiemannianMetric (𝓡 2) ∞ SurfacePlane (TangentSpace (𝓡 2) : U → Type))
        (S u : U → ℝ),
        let jU : M → U := fun x => ⟨j x, hU (mem_range_self x)⟩
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ S ∧ (∀ y, 0 < S y) ∧ (∀ x, S (jU x) = σ x) ∧
        (∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          G.inner (jU x) (mfderiv (𝓡∂ 2) (𝓡 2) jU x v) (mfderiv (𝓡∂ 2) (𝓡 2) jU x w) =
            g.inner x v w) ∧
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ y, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u y ≠ 0) ∧
        (∀ e ∈ atlas SurfacePlane U, ∀ z ∈ e.target,
          let Gz : SurfacePlane → Matrix (Fin 2) (Fin 2) ℝ := fun w => Matrix.of fun k l =>
            G.inner (e.symm w)
              (mfderiv (𝓡 2) (𝓡 2) e.symm w (EuclideanSpace.single k 1))
              (mfderiv (𝓡 2) (𝓡 2) e.symm w (EuclideanSpace.single l 1))
          coordinateDivergence (fun w => WithLp.toLp 2
            (S (e.symm w) • fluxVector p (Gz w) (WithLp.ofLp (gradient (u ∘ e.symm) w)))) z = 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : M, ∃ v : TangentSpace (𝓡∂ 2) x,
          g.inner x v v ≤ 1 ∧ ε ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (u ∘ jU) x v := by
  have : Nonempty (SurfaceExtension.Boundary M) := ⟨⟨hbd.some, hbd.some_mem⟩⟩
  obtain ⟨d⟩ := SurfaceExtension.nonempty_data (M := M)
  obtain ⟨U, hU, κ, lf, hκ, hImm, hlf, -, -, hConf⟩ :=
    ImmersionGlue.exists_conformalPhase_of_orientedAtlas hc horient hcover g d
  obtain ⟨gU, σU, hσU, hσUpos, hσUread, -, -, W, hWU, u, hW, hu, hNZ, hFloor, hEq⟩ :=
    d.exists_intrinsicAmbientConformalSolution hp U hU κ hκ hImm lf hlf g σ hσ hσpos hConf
  let l : W → U := fun y => ⟨y.val, hWU y.property⟩
  have hl : ContMDiff (𝓡 2) (𝓡 2) ∞ l :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_subtype_val (n := ∞))
  have hlImm : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 2) l y) := by
    intro y v w hvw
    apply TauCeti.Manifold.mfderiv_subtype_val_injective (I := 𝓡 2) y
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := l) v,
      ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := l) w] at hvw
    exact hvw
  have hκW : ContMDiff (𝓡 2) (𝓡 2) ∞ (κ ∘ l) := hκ.comp hl
  have hImmW : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 2) (κ ∘ l) y) := by
    intro y
    rw [mfderiv_comp y (hκ.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))]
    exact (hImm _).comp (hlImm y)
  have hlfW : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (lf ∘ l) := hlf.comp hl
  let Gm := surfaceConformalDevelopingMetric (κ ∘ l) hκW hImmW (lf ∘ l) hlfW
  refine ⟨d.Space, inferInstance, inferInstance, inferInstance, inferInstance, d.inclusion,
    d.smooth_inclusion, d.inclusion_embedding, d.inclusion_mfderiv_injective, W, hW, Gm, σU ∘ l, u,
    ?_⟩
  intro jU
  have hjW : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ jU := fun x =>
    ((ContMDiffAt.subtypeVal_comp_iff W jU x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  refine ⟨hσU.comp hl, fun y => hσUpos _, fun x => hσUread x, fun x v w => ?_, hu, hNZ,
    fun e he z hz => ?_, ?_⟩
  · rw [surfaceConformalDevelopingMetric_inner,
      ← mfderiv_comp_apply x (hκW.mdifferentiableAt (by simp)) (hjW.mdifferentiableAt (by simp)) v,
      ← mfderiv_comp_apply x (hκW.mdifferentiableAt (by simp)) (hjW.mdifferentiableAt (by simp)) w]
    exact (hConf x v w).symm
  · exact ImmersionGlue.chartEquation_of_positive (κ ∘ l) hκW hImmW (lf ∘ l) hlfW (σU ∘ l) u p
      hEq he hz
  · obtain ⟨ε, hε, hb⟩ := hFloor
    exact ⟨ε, hε, fun x => ImmersionGlue.exists_unit_of_le_norm_mgradient g _ hε x (hb x)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_1_2
