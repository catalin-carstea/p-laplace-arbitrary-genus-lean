# Independent review of the Mathlib-only definitions

The baseline is commit `88ddc1b034f6c229b9135e86e348f247a316a5c9` and the
[selected manuscript](../manuscript/p_Laplace_arbitrary_genus.tex).
The independent reader `/root/plaplace_statement_reader` compared checksummed
candidate files to the manuscript and Lean proof interfaces in a read-only
review. The reader passed the following scope.

- Theorem 1.2 uses the original oriented chart hypotheses, embedding, extensions,
  uniform lower bound, and classical equation in every chart. The weighted flux
  uses the square root of the metric determinant and the covector length to
  the power `p-2`. The coordinate divergence is the sum of the two partial
  derivatives. See manuscript lines 255–270 and the
  [released theorem](../Solution.lean#L133).
- The local weak Sobolev graph uses the same additive Haar measure, restriction
  to the open chart, scalar and gradient projections, and integration-by-parts
  identities on all compactly supported smooth tests.
- The local boundary graph uses Lebesgue measure in the boundary coordinate
  and its positive increments. The forward difference quotient gives order
  `1 - 1/p` for the manuscript range. The full symmetric Gagliardo integral
  is twice the positive-increment integral. This is the real-line graph used
  on a localized coordinate piece.

The following command checks the local proof interfaces with the pinned toolchain.

~~~sh
lake build +MathlibOnly.NoncriticalEquivalence +MathlibOnly.SobolevEquivalence +MathlibOnly.BoundaryTraceEquivalence
~~~

## Recovery statements 1.1 and 1.3

A separate independent reading by `/root/plaplace_statement_reader` passed
the mathematical fidelity of the checksummed recovery statement. The compatible
chart jets agree almost everywhere on overlaps in the source coordinates.
The closure of the interior smooth jets in the finite product jet norm
describes the kernel of the boundary trace. The quotient energy is the same
partition-weighted infimum, including the metric density and factor `1/p`.

Trace surjectivity makes equality for compatible lifts cover all trace data.
Taking the Fréchet derivative recovers equality of the weak DN maps. In the
other direction Euler's identity recovers the energy by evaluating each DN
map on its own trace. See the released
[zero-trace characterization](../Library/SurfaceZeroTrace.lean),
[reduced-energy specification](../Library/SurfaceReducedResponse.lean), and
[Euler identity](../Library/SurfaceReducedEuler.lean).

The Mathlib-only recovery modules compile with the pinned Mathlib alone. The
[compatible-jet adapter](../MathlibOnly/SurfaceSobolevEquivalence.lean) checks
the correspondence of the local values and weak gradients. The global
proof transport for the recovery statements is in progress.
