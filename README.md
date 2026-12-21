# The inverse problem for the p-Laplacian on bordered surfaces in Lean

**Project authors** · Cătălin I. Cârstea, Manas Kar and Subham Mishra

This repository formalizes nine theorems of [*The inverse boundary value problem for the p-Laplacian on bordered surfaces of arbitrary genus*](manuscript/p_Laplace_arbitrary_genus.pdf).
The surface $M$ is compact, connected and oriented, with smooth nonempty boundary. It may have any genus and any number of boundary components.

**Main theorem (1.1).** For $1<p<\infty$ with $p\neq 2$, two smooth metrics $g_1,g_2$ on $M$ have the same nonlinear Dirichlet-to-Neumann map for $\mathrm{div}_g(|du|_g^{p-2}\nabla_g u)=0$ exactly when $\Phi^*g_2=g_1$ for an orientation-preserving smooth diffeomorphism $\Phi$ of $M$ that fixes the boundary pointwise.

| Theorem | Content | Statement | Lean proof |
| --- | --- | --- | --- |
| 1.1 | Metric recovery and its converse | [Unweighted recovery](MathlibOnly/Recovery.lean) | [`theorem_1_1`](MathlibOnly/RecoveryResults.lean) |
| 1.2 | A smooth solution with nowhere vanishing differential | [Noncritical solution](MathlibOnly/Noncritical.lean) | [`theorem_1_2`](MathlibOnly/NoncriticalResults.lean) |
| 1.3 | Weighted recovery and uniqueness on a known metric | [Weighted recovery](MathlibOnly/Recovery.lean) | [`theorem_1_3`](MathlibOnly/RecoveryResults.lean) |
| 1.4 | One trace for metrics near a flat metric and a range of exponents | [Fixed boundary datum](MathlibOnly/FixedBoundaryData.lean) | [`theorem_1_4`](MathlibOnly/FixedBoundaryResults.lean) |
| 1.6 | Metric recovery from symmetric second responses | [Second responses](MathlibOnly/SecondResponse.lean) | [`theorem_1_6`](MathlibOnly/SecondResponseResults.lean) |
| 1.7 | Genus from boundary winding | [Winding and genus](MathlibOnly/Winding.lean) | [`theorem_1_7`](MathlibOnly/WindingResults.lean) |
| 11.5 | Recovery for a mixed quadratic and $p$-homogeneous energy | [Mixed recovery](MathlibOnly/MixedRecovery.lean) | [`theorem_11_5`](MathlibOnly/MixedResults.lean) |
| 12.2 | The quadratic second response of the energy | [Quadratic response](MathlibOnly/QuadraticResponse.lean) | [`theorem_12_2`](MathlibOnly/QuadraticResults.lean) |
| A.1 | Linear anisotropic recovery | [Linear recovery](MathlibOnly/LinearRecovery.lean) | [`theorem_A_1`](MathlibOnly/LinearResults.lean) |

Import [`Solution`](Solution.lean) for the nine proofs in the
`PLaplaceGenus.MathlibOnly` namespace. The theorem statements and their definitions
depend on Mathlib. The proofs also use the bundled Tau Ceti library.
[Examples](Consumer.lean) recover a weight on a known metric and relate equal
reduced energies to a boundary-fixing isometry.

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
The first build compiles the bundled proof libraries. It took about six and a half hours on a laptop with 16 GB of RAM, compiling one module at a time. Allow 30 GiB of free disk space.
The [Lean checks](Check.lean) cover the axiom lists and statement dependencies of all nine theorems. [Verification notes](docs/VALIDATION.md) describe the checks.

| Path | Contents |
| --- | --- |
| [`Solution.lean`](Solution.lean), [`Consumer.lean`](Consumer.lean) | The public proof import and two applications |
| [`Proof/Glue/`](Proof/Glue/) | The final assembly of each theorem |
| [`Library/`](Library/) | The p-Laplace development |
| [`Proof/`](Proof/) | Further parts of the development and supplementary library files |
| [`TauCeti/`](TauCeti/) | Bundled Tau Ceti modules |

## License and citation

Original contributions use the [BSD 3-Clause License](LICENSE).
The [citation file](CITATION.cff) lists the project authors.
[Third-party notices](THIRD_PARTY_NOTICES.md) identify Tau Ceti, the Mathlib ports and the earlier formalization used here.
