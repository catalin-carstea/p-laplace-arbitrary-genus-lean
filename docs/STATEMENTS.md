# How the statements appear in Lean

The [theorem table](../README.md) links to the exact statement definitions and proofs.
The statement of Theorem 1.4 includes its Hölder norms in
[FixedBoundaryData.lean](../MathlibOnly/FixedBoundaryData.lean).

## Common conventions

* **Surface.** `M : Type` is compact, connected and Hausdorff, with charts in `EuclideanHalfSpace 2`, a smooth structure and nonempty boundary. Metrics are Mathlib's `ContMDiffRiemannianMetric`, smooth up to the boundary.
* **Charts and orientation.** Each statement holds for every finite family `c` of atlas charts with positive transition Jacobians whose half-radius sources cover `M`, one of them centred on the boundary. The family fixes the orientation. Compatible chart jets and their trace relation give the Sobolev traces on the boundary.
* **Boundary maps.** $\Lambda_{p,\sigma,g}$ is the Fréchet derivative of the reduced energy $f\mapsto\min\{\tfrac1p\int\sigma|du|^p : u|_{\partial M}=f\}$. [`surfaceReducedEnergy_spec`](../Library/SurfaceReducedResponse.lean) shows that the derivative exists at every trace and equals the weak pairing $\int\sigma|du|^{p-2}\langle du,dv\rangle$. `SameReducedEnergy` expresses equality of the reduced energies for every compatible trace and subordinate partition of unity. The proof identifies this equality with equality of the boundary maps.
* **Pullbacks** are written pointwise on tangent vectors.

## Individual theorems

* **1.2.** The larger surface is a smooth surface `N` without boundary containing an embedded copy of `M`. The solution is smooth on an open set `U` around `M`, satisfies the equation in every chart of `U`, and has nonzero differential on all of `U`.
* **1.3.** The known metric in part (ii) is the hypothesis `g₁ = g₂`.
* **1.4.** The perturbed metric is $C^1$ with finite $C^{1,\alpha}$ distance to $g_0$. The norms are maxima over the chosen charts, so the constants may depend on them.
* **1.6.** The hypotheses are read in one arbitrary subordinate partition. The energy does not depend on it.
* **1.7.** The Euler characteristic is that of a finite CW structure on `M`. The genus is that of the closed surface obtained by attaching one disc along each boundary circle, and the statement includes the existence of such a family of circles. The maximum is stated as an upper bound together with its attainment.
* **11.5.** The exponents 2 and $r\neq2$ are given in increasing order, and the trace space uses the larger one.
* **12.2.** $Q_f(k)$ is written as an infimum over the admissible class. The nondegeneracy assumption holds on an arbitrary open set containing $\Gamma$. Attainment of the minimum is not part of the statement.
* **A.1.** Conductivities are densities given by coefficient matrices in the charts, with the transformation law of a density.
