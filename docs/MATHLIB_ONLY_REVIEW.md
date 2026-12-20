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
the correspondence of the local values and weak gradients. The
[trace adapter](../MathlibOnly/SurfaceTraceEquivalence.lean) proves that the
boundary traces of two released sections agree exactly when the difference of
their jets lies in the closure of the smooth interior jets. Its proof uses
the isometric inclusion of the released section space into the finite product
of chart jet spaces and the released characterization of the trace kernel.
The
[reduced-energy adapter](../MathlibOnly/SurfaceEnergyEquivalence.lean) checks
both the equality of the two presentations of the infimum and the equivalence
between equality of reduced energies and equality of the released nonlinear
DN responses. The axiom audit reports `propext`, `Classical.choice`, and
`Quot.sound`. The published proof entry points for 1.1 and 1.3 are in the
original interface.


## Remaining statements

The independent reader `/root/plaplace_statement_reader` passed the mathematical
fidelity of Theorems 1.4, 1.6, 1.7, 11.5, 12.2, and A.1 after comparing their
checksummed source to the frozen Lean statements and the selected manuscript.

- Theorem 1.4 retains the fixed affine boundary datum, the norm in the same
  compact coordinate cores, the common estimates over the exponent interval,
  and the lower gradient bound.
- Theorem 1.6 compares the common limits of the symmetric second quotients along
  every smooth trace direction.
- Theorem 1.7 retains the positive boundary parametrizations, physical density,
  winding convention, and equality case. Its topology uses the alternating
  cell count of a finite CW model and the rank of rational first homology of
  the explicit disk attachment. The [topology adapter](../MathlibOnly/SurfaceTopologyEquivalence.lean)
  checks that the two attachments are homeomorphic and that the Euler
  characteristic and capped genus agree. Its axiom audit reports
  `propext`, `Classical.choice`, and `Quot.sound`.
- Theorem 11.5 minimizes the sum of the two energy terms over a common trace
  fiber at the larger exponent. The radial integral of the released DN response
  gives the reduced energy. The [mixed-energy adapter](../MathlibOnly/MixedEquivalence.lean)
  proves the equivalence between equality of the quotient energies and equality
  of the released mixed boundary maps. Its axiom audit reports `propext`,
  `Classical.choice`, and `Quot.sound`.
- Theorem 12.2 retains both quadratic infima. The subquadratic case uses the
  quadratic-exponent trace fiber and restricts gradients on the critical set.
- Theorem A.1 compares the weak current pairings for harmonic lifts using one
  common subordinate partition. The released bounded lifts and bilinear
  response exist, and agree with these pairings by harmonic uniqueness and
  trace surjectivity. The [linear adapter](../MathlibOnly/LinearRecoveryEquivalence.lean)
  proves this equivalence in Lean and checks the correspondence of the smoothness
  and pullback predicates. [`MathlibOnly.theorem_A_1`](../MathlibOnly/LinearResults.lean)
  compiles against the released proof. Its axiom audit reports `propext`,
  `Classical.choice`, and `Quot.sound`.

Lean checks the correspondence of smooth traces, energy minimizers, the
scalar directional derivative and the symmetric second quotient in the
[response adapter](../MathlibOnly/ResponseEquivalence.lean). The
[quadratic adapter](../MathlibOnly/QuadraticEquivalence.lean) checks both
quadratic infima against the released definitions. This includes the restricted
trial space in the subquadratic case. The axiom audit of these adapters reports
`propext`, `Classical.choice`, and `Quot.sound`.

All nine statement modules were compiled independently of the Tau Ceti
libraries. The axiom audit of their proposition declarations reports only
`propext`, `Classical.choice`, and `Quot.sound`. The other transported theorem entry
points are still being checked against the released proofs.
