# Verification

The nine theorems were checked together as one Leanflow release on 16 December 2026. The check compiled [Solution.lean](../Solution.lean), [Consumer.lean](../Consumer.lean) and the assembly in [Proof/Glue](../Proof/Glue/), compared the statements with the reviewed reference, audited the axioms and replayed the proof in a fresh Lean kernel. The [release record](provenance/release.json) gives the contract and check identifiers and the library digests.

The check used the other bundled modules as compiled libraries. Their sources here keep the module names and contents used to build those libraries. Recompiling them and comparing the result byte for byte with the checked libraries is a separate test. It has been done for 475 of the bundled modules, all identical. [Compared modules](provenance/source-match.txt)

In a fresh clone, Lake resolves all bundled modules, and a sample of 409 modules from the different parts of the package compiled without errors. Lake records the package name in compiled files, so they differ from the checked libraries in that respect. A complete build from a fresh clone has not been run yet. Follow the [build instructions](../README.md#build-and-check) to run it.

[Check.lean](../Check.lean) prints the axioms of the nine theorems and the two examples. Each should list only `propext`, `Classical.choice` and `Quot.sound`.

Three separate AI reader sessions compared the statements with the manuscript, and a fourth read the proof. The project commissioner ratified the result, including the [statement conventions](STATEMENTS.md) and the differences from the manuscript's proofs.

To verify the package files on Linux, run `sha256sum --quiet -c SHA256SUMS` from the repository root.
