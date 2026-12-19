module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section
noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace ENNReal

namespace PLaplaceGenus.MathlibOnly

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The integration-by-parts test for a scalar value and a weak coordinate gradient.
The value and gradient are restricted to the open domain. -/
def WeakJet (μ : Measure Plane) (Ω : Opens Plane) (u : Plane → ℝ) (g : Plane → Plane) : Prop :=
  ∀ (φ : 𝓓(Ω, ℝ)) (v : Plane),
    ∫ x in Ω, (lineDeriv ℝ (φ : Plane → ℝ) x v * u x + φ x * inner ℝ (g x) v) ∂μ = 0

/-- The actual value-gradient graph underlying a first-order chart Sobolev space.
The two components use the Euclidean product norm. -/
abbrev JetLp (μ : Measure Plane) (Ω : Opens Plane) (p : ℝ≥0∞) :=
  Lp (WithLp 2 (ℝ × Plane)) p (μ.restrict Ω)

variable {μ : Measure Plane} {Ω : Opens Plane} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Read the scalar component of the jet in the restricted (L^p) space. -/
def jetValue : JetLp μ Ω p →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
  (WithLp.fstL 2 ℝ ℝ Plane).compLpL p (μ.restrict Ω)

/-- Read the coordinate gradient component of the jet in the restricted (L^p) space. -/
def jetGradient : JetLp μ Ω p →L[ℝ] Lp Plane p (μ.restrict Ω) :=
  (WithLp.sndL 2 ℝ ℝ Plane).compLpL p (μ.restrict Ω)

/-- First-order Sobolev membership written without a library-specific weak-derivative predicate. -/
def IsSobolevJet (J : JetLp μ Ω p) : Prop :=
  WeakJet μ Ω (jetValue J) (jetGradient J)

end PLaplaceGenus.MathlibOnly
