# Proof guide

The [theorem table](../README.md) lists all nine proofs. The proof modules use the analytical and geometric results in [Library](../Library/) and the assembly in [Proof/Glue](../Proof/Glue/).

## Existence of a noncritical solution (1.2)

A [holomorphic immersion](../Library/GNImmersionProved.lean) of the surface gives two global phase variables, used by the [conformal phase construction](../Proof/Glue/ImmersionConformal.lean). The modulated Wolff profile, the finite-order correction, the Carleman estimate and the final contraction lead to the [solution on the surface](../Library/WolffSolvePreparedFamily.lean). This follows the manuscript. The proof of the immersion theorem takes a nowhere vanishing holomorphic 1-form on a punctured closed surface and removes its periods.

## Recovery of the metric (1.1, 1.3, 1.6)

Equal boundary maps transfer noncriticality from the first metric to the [second](../Proof/Glue/SurfaceCommonTraceNoncritical.lean) by a homotopy of the boundary data and the negative sign of interior critical indices. The equations are then linearized at the common trace. Theorem A.1 recovers the conductivity density, and the metric follows [pointwise](../Library/ReconstructionCallersAnyAtlas.lean).

Theorem 1.3 applies 1.1 to the metrics $\sigma^{2/(2-p)}g$ when $p\neq2$. Uniqueness of the weight uses [conformal rigidity](../Library/ConformalRigidity.lean), and $p=2$ is treated separately through A.1. Theorem 1.6 first recovers the current from the [symmetric responses](../Library/HomogeneousSecondResponse.lean) by homogeneity.

The negative index comes from a [Stoilow factorization](../Library/WeakNaturalGradientStoilow.lean) of the natural gradient. The manuscript cites Alessandrini and Sigalotti for this step.

## The linear theorem (A.1)

The manuscript cites Henkin and Santacesaria. The [formal proof](../Library/TheoremA1Inverse.lean) is self-contained. It first recovers the [conformal structure](../Library/HolomorphicTraceGlobalAssembly.lean) by transferring boundary traces of holomorphic functions between the two surfaces. It then recovers the remaining [scalar factor](../Library/ScalarRecoveryFinal.lean) with complex geometric optics solutions that have a holomorphic phase. The [assembly](../Library/SurfaceInverseSplitDN.lean) combines the two steps.

## The fixed trace near a flat metric (1.4)

The [strong solution branch](../Library/SurfaceFlatStrongFixedTraceTheorem.lean) is constructed near each exponent, and compactness of the interval gives uniform constants. The manuscript uses one contraction for the whole interval. The glue identifies this branch with the [variational solution](../Proof/Glue/FixedSolution.lean).

## The genus formula (1.7)

The [measured winding](../Library/SurfaceCanonicalMeasuredWinding.lean) equals the sum of the interior critical indices minus $\chi(M)$. The indices are negative, so $-\chi(M)$ is an upper bound, with equality exactly for noncritical solutions. Theorem 1.2 gives [attainment](../Library/SurfaceCanonicalMeasuredMaximum.lean). A Morse-theoretic count gives $\chi(M)$, where the manuscript uses the Gauss–Bonnet formula. [Capping the boundary circles](../Library/Topology/SurfaceCapNativeGenus.lean) relates $\chi(M)$ to the genus.

## Mixed energies and the second variation (11.5, 12.2)

Scaling the boundary values separates the [two pure maps](../Library/MixedGaugeForward.lean). Theorems A.1 and 1.3 then give the diffeomorphisms, which are shown to [coincide](../Library/SurfaceMixedRecovery.lean).

Theorem 12.2 has separate proofs for [$p>2$](../Proof/Glue/Form122Super.lean) and [$p<2$](../Proof/Glue/Form122Sub.lean).
