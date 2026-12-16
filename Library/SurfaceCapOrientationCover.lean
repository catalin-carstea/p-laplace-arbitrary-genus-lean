import TauCeti.Geometry.Manifold.Orientation.Pullback

noncomputable section

open Set Function Filter Module TauCeti
open scoped Manifold Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) 1 X]
  {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)]
  [∀ j, ChartedSpace E (U j)] [∀ j, IsManifold 𝓘(ℝ,E) 1 (U j)]
  {φ : ∀ j, U j → X}
  (smooth : ∀ j, IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) 1 (φ j))
  (o : ∀ j, Manifold.Orientation 𝓘(ℝ,E) (U j) (Fin 2))

/-- Transport a piece orientation to the target by its local differential. -/
def orientationOfPieceAt (j : J) (x : U j) :
    _root_.Orientation ℝ (TangentSpace 𝓘(ℝ,E) (φ j x)) (Fin 2) :=
  _root_.Orientation.map (Fin 2) ((smooth j x).mfderivToContinuousLinearEquiv one_ne_zero).toLinearEquiv
    ((o j).orientationAt x)

/-- Orient a manifold by a family of local diffeomorphisms whose transported
orientations agree on every overlap. -/
def orientationOfCompatiblePieces
    (cover : ∀ x, ∃ j y, φ j y = x)
    (model : _root_.Orientation ℝ E (Fin 2)) (hcard : Fintype.card (Fin 2) = finrank ℝ E)
    (compatible : ∀ j k x y, φ j x = φ k y →
      orientationOfPieceAt smooth o j x = orientationOfPieceAt smooth o k y) :
    Manifold.Orientation 𝓘(ℝ,E) X (Fin 2) := by
  let F (p : X) : _root_.Orientation ℝ (TangentSpace 𝓘(ℝ,E) p) (Fin 2) :=
    orientationOfPieceAt smooth o (cover p).choose (cover p).choose_spec.choose
  have hmatch (j : J) (y : U j) : F (φ j y) = orientationOfPieceAt smooth o j y :=
    compatible _ _ _ _ (cover (φ j y)).choose_spec.choose_spec
  refine Manifold.Orientation.ofVectorBundleOrientation model hcard ⟨F,?_⟩
  intro p
  obtain ⟨j,y,rfl⟩ := cover p
  exact (smooth j y).eventually_mapOrientation_eq (o j) F (.of_forall fun z =>
    ⟨(smooth j z).mfderivToContinuousLinearEquiv one_ne_zero,rfl,(hmatch j z).symm⟩)


/-- Each piece inclusion preserves orientation from its supplied orientation
to the orientation assembled on the target. -/
theorem isOrientationPreservingAt_orientationOfCompatiblePieces
    (cover : ∀ x, ∃ j y, φ j y = x)
    (model : _root_.Orientation ℝ E (Fin 2)) (hcard : Fintype.card (Fin 2) = finrank ℝ E)
    (compatible : ∀ j k x y, φ j x = φ k y →
      orientationOfPieceAt smooth o j x = orientationOfPieceAt smooth o k y)
    (j : J) (x : U j) :
    Manifold.Orientation.IsOrientationPreservingAt (o j)
      (orientationOfCompatiblePieces smooth o cover model hcard compatible) (φ j) x := by
  refine ⟨(smooth j x).mfderivToContinuousLinearEquiv one_ne_zero,rfl,?_⟩
  change orientationOfPieceAt smooth o j x =
    (orientationOfCompatiblePieces smooth o cover model hcard compatible).orientationAt (φ j x)
  rw [orientationOfCompatiblePieces, Manifold.Orientation.orientationAt_ofVectorBundleOrientation]
  exact (compatible _ _ _ _ (cover (φ j x)).choose_spec.choose_spec).symm

omit [IsManifold 𝓘(ℝ,E) 1 X] in
/-- If two piece orientations come from the same oriented overlap, their
pushforwards along the agreed overlap map coincide there. -/
theorem orientationOfPieceAt_eq_of_overlap
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ,E) 1 V]
    (v : Manifold.Orientation 𝓘(ℝ,E) V (Fin 2))
    {j k : J} {f : V → U j} {g : V → U k} {z : V}
    (hf : Manifold.Orientation.IsOrientationPreservingAt v (o j) f z)
    (hg : Manifold.Orientation.IsOrientationPreservingAt v (o k) g z)
    (h : φ j ∘ f = φ k ∘ g) :
    orientationOfPieceAt smooth o j (f z) = orientationOfPieceAt smooth o k (g z) := by
  obtain ⟨Df,hDf,hFo⟩ := hf
  obtain ⟨Dg,hDg,hGo⟩ := hg
  let A := (smooth j (f z)).mfderivToContinuousLinearEquiv one_ne_zero
  let B := (smooth k (g z)).mfderivToContinuousLinearEquiv one_ne_zero
  have hA : (A : TangentSpace 𝓘(ℝ,E) (f z) →L[ℝ] TangentSpace 𝓘(ℝ,E) (φ j (f z))) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (φ j) (f z) := rfl
  have hB : (B : TangentSpace 𝓘(ℝ,E) (g z) →L[ℝ] TangentSpace 𝓘(ℝ,E) (φ k (g z))) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (φ k) (g z) := rfl
  have hEq : Df.trans A = Dg.trans B := by
    apply ContinuousLinearEquiv.ext
    funext u
    change A (Df u) = B (Dg u)
    have hj : A (Df u) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (φ j ∘ f) z u := by
      simp only [mfderiv_comp z ((smooth j (f z)).contMDiffAt.mdifferentiableAt one_ne_zero)
        (mdifferentiableAt_of_isInvertible_mfderiv ⟨Df,hDf⟩), ← hA, ← hDf,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hk : B (Dg u) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (φ k ∘ g) z u := by
      simp only [mfderiv_comp z ((smooth k (g z)).contMDiffAt.mdifferentiableAt one_ne_zero)
        (mdifferentiableAt_of_isInvertible_mfderiv ⟨Dg,hDg⟩), ← hB, ← hDg,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact hj.trans ((congrArg (fun F : V → X => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F z u) h).trans hk.symm)
  change _root_.Orientation.map (Fin 2) A.toLinearEquiv ((o j).orientationAt (f z)) =
    _root_.Orientation.map (Fin 2) B.toLinearEquiv ((o k).orientationAt (g z))
  rw [← hFo,← hGo,← _root_.Orientation.map_trans,← _root_.Orientation.map_trans,
    ← ContinuousLinearEquiv.trans_toLinearEquiv,← ContinuousLinearEquiv.trans_toLinearEquiv,hEq]; rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.orientationOfCompatiblePieces

#print axioms PLaplaceGenus.isOrientationPreservingAt_orientationOfCompatiblePieces
