# Third-party code and attribution

The project authors are Cătălin I. Cârstea, Manas Kar and Subham Mishra. Original contributions use the [BSD 3-Clause License](LICENSE). The development includes AI-assisted proof work.

The [module inventory](docs/provenance/modules.json) gives the origin and SHA-256 checksum of every bundled Lean file. Copyright and author notices are preserved in the sources.

## Tau Ceti

Most files under `TauCeti/` are [Tau Ceti](https://github.com/TauCetiProject/TauCeti) code under the [Apache License, Version 2.0](licenses/TauCeti-Apache-2.0.txt).

| Files | Source |
| --- | --- |
| 2,982 under `TauCeti/` | Revision [`66dd4d8d`](https://github.com/TauCetiProject/TauCeti/tree/66dd4d8d998fcbed48790b21b52684eac07e215c), adapted to the older Lean and Mathlib pinned here. 2,342 are unchanged and 640 are modified. |
| 57 under `TauCeti/Backport/` | Written for this adaptation or copied from newer Mathlib, with the original notices where copied |
| 24 under `TauCeti/` | Revision [`4d91513e`](https://github.com/TauCetiProject/TauCeti/tree/4d91513e4d30746eb1fa96658c18e051c772e55e) |
| 158 under `Proof/*Supplement/TauCeti/` | Revision `4d91513e`, mostly through the conformal Poisson package below, some with adapted imports or proofs |
| 48 others, marked `tauceti-adapted` | Adapted from Tau Ceti |

The modifications are import changes, renamed identifiers, and proof changes for the older Mathlib. The statement changes that this required are listed in the [adaptation notes](docs/provenance/TAUCETI_BACKPORT.md). Two proofs, in [`Bergman/Restriction.lean`](TauCeti/Analysis/Complex/HolomorphicFunctions/Bergman/Restriction.lean) and [`Contour/Cycle/Winding.lean`](TauCeti/Analysis/Contour/Cycle/Winding.lean), were rewritten so that Lean's kernel can replay them in moderate memory.

Some Tau Ceti files credit further authors, including Kitware, the Lean FRO and individual contributors, in their headers.

## Mathlib ports

Six files in `Library/` reproduce or adapt Mathlib code by Vincent Beffara, Stefan Kebekus and Yury Kudryashov under the [Apache License, Version 2.0](licenses/Mathlib-Apache-2.0.txt). They are marked `mathlib-port` in the inventory.

## Conformal Poisson formalization

The Tau Ceti supplements under `Proof/` follow the packaging of Cătălin I. Cârstea, Tony Liimatainen, Yi-Hsuan Lin and William Trad's [conformal Poisson formalization](https://github.com/catalin-carstea/arxiv-2610.13592-lean), distributed under its [BSD 3-Clause License](licenses/ConformalPoisson-BSD-3-Clause.txt).

Lean, Mathlib and the other [pinned dependencies](lake-manifest.json) retain their own licenses.
