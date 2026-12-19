# The inverse problem for the p-Laplacian on bordered surfaces in Lean

**Project authors** · Cătălin I. Cârstea, Manas Kar and Subham Mishra

This repository formalizes nine theorems of [*The inverse boundary value problem for the p-Laplacian on bordered surfaces of arbitrary genus*](manuscript/p_Laplace_arbitrary_genus.pdf).
The surface $M$ is compact, connected and oriented, with smooth nonempty boundary. It may have any genus and any number of boundary components.

**Main theorem (1.1).** For $1<p<\infty$ with $p\neq 2$, two smooth metrics $g_1,g_2$ on $M$ have the same nonlinear Dirichlet-to-Neumann map for $\mathrm{div}_g(|du|_g^{p-2}\nabla_g u)=0$ exactly when $\Phi^*g_2=g_1$ for an orientation-preserving smooth diffeomorphism $\Phi$ of $M$ that fixes the boundary pointwise.

| Result | Content | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | Recovery of the metric, with converse | [`theorem_1_1`](Solution.lean#L105) |
| Theorem 1.2 | A smooth solution with nowhere vanishing differential, for every $1<p<\infty$ | [`theorem_1_2`](Solution.lean#L133) |
| Theorem 1.3 | Weighted equation: recovery of $\sigma^{2/(2-p)}g$, and of $\sigma$ when $g$ is known | [`theorem_1_3`](Solution.lean#L174) |
| Theorem 1.4 | One trace that works near a flat metric for a whole interval of exponents | [`theorem_1_4`](Solution.lean#L213) |
| Theorem 1.6 | Recovery from symmetric second variations of the energy | [`theorem_1_6`](Solution.lean#L269) |
| Theorem 1.7 | The genus from the winding of the boundary data | [`theorem_1_7`](Solution.lean#L315) |
| Theorem 11.5 | Recovery for an energy with a quadratic and a $p$-homogeneous term | [`theorem_11_5`](Solution.lean#L390) |
| Theorem 12.2 | The second variation of the energy as a quadratic form | [`theorem_12_2`](Solution.lean#L442) |
| Theorem A.1 | The linear anisotropic inverse theorem on $M$ | [`theorem_A_1`](Solution.lean#L86) |

All declarations are in the namespace `PLaplaceGenus`. Import [`Solution`](Solution.lean) to use them. The [examples](Consumer.lean) recover a weight on a known metric and pass between an isometry and equal boundary maps.

## Mathlib-only statements and local definitions

[MathlibOnly/Noncritical.lean](MathlibOnly/Noncritical.lean) states Theorem 1.2
using the ordinary determinant, inverse metric, and Euclidean divergence in
the half-plane charts. [MathlibOnly/Sobolev.lean](MathlibOnly/Sobolev.lean) and
[MathlibOnly/BoundaryTrace.lean](MathlibOnly/BoundaryTrace.lean) give the
independent local weak-derivative and fractional boundary graph definitions.
Each statement file can be copied into a project with only the pinned Mathlib
dependency. The checked equivalence files connect these definitions to the
released chart, flux, and function-space representations.

[MathlibOnly/Recovery.lean](MathlibOnly/Recovery.lean) states Theorems 1.1
and 1.3 through equality of the reduced energy. The underlying surface jets,
zero-trace closure, and chart energy are explicit in the Mathlib-only
definitions. The published recovery proofs use the equivalent Dirichlet-to-Neumann
formulation. The independent reading covers this correspondence and the Lean
bridge to the full released boundary operator is being checked.

See the [independent review](docs/MATHLIB_ONLY_REVIEW.md) for scope and
verification commands.

## Manuscript and proofs

The [LaTeX source](manuscript/p_Laplace_arbitrary_genus.tex) and [PDF](manuscript/p_Laplace_arbitrary_genus.pdf) are the draft that was formalized.
The [statement notes](docs/STATEMENTS.md) explain how surfaces, trace spaces and boundary maps appear in Lean.
The [proof guide](docs/PROOF_GUIDE.md) gives the route of each proof and its main files. Theorem A.1, the holomorphic immersion theorem and the index lemma, which the manuscript cites, are proved here.

## Build and check

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root run

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Check.lean
```

The package pins Lean 4.36.0-rc2 and Mathlib revision `2ddf59c8f14245864e6c0ed227a2dab76b9efea2`.
The first build compiles 5,793 bundled modules. It took about six and a half hours on a laptop with 16 GB of RAM, compiling one module at a time. Allow 30 GiB of free disk space.
[Validation notes](docs/VALIDATION.md) give the release identifiers and the expected axiom output.

| Path | Contents |
| --- | --- |
| [`Solution.lean`](Solution.lean), [`Consumer.lean`](Consumer.lean) | The nine theorems and two applications |
| [`Proof/Glue/`](Proof/Glue/) | The final assembly of each theorem |
| [`Library/`](Library/) | The p-Laplace development |
| [`Proof/`](Proof/) | Further parts of the development and supplementary library files |
| [`TauCeti/`](TauCeti/) | Bundled Tau Ceti modules |

## License and citation

Original contributions use the [BSD 3-Clause License](LICENSE).
The [citation file](CITATION.cff) lists the project authors.
[Third-party notices](THIRD_PARTY_NOTICES.md) identify Tau Ceti, the Mathlib ports and the earlier formalization used here.
