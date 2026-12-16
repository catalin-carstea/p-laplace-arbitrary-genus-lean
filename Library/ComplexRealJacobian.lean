import MetricSupport.Reconstruction
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

open scoped Matrix

namespace PLaplaceGenus

/-- Matrix of a real derivative in the positively oriented complex basis
given by (1,i). -/
noncomputable def complexRealJacobian (D : ℂ →L[ℝ] ℂ) : Mat₂ :=
  !![(D 1).re, (D Complex.I).re; (D 1).im, (D Complex.I).im]

end PLaplaceGenus
