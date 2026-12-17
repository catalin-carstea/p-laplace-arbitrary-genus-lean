# Verification

The nine theorems were checked together as one Leanflow release on 16 December 2026. The check compiled [Solution.lean](../Solution.lean), [Consumer.lean](../Consumer.lean) and the assembly in [Proof/Glue](../Proof/Glue/), compared the statements with the reviewed reference, audited the axioms and replayed the proof in a fresh Lean kernel. The [release record](provenance/release.json) gives the contract and check identifiers and the library digests.

That check compiled 70 of the 5,793 bundled modules and used the other 5,723 as compiled libraries. All 5,723 have since been recompiled from the sources here, under their original package names, and compared byte for byte with those libraries. They match. `IntrinsicMetricRescale` needs the instance search limit set for it in `lakefile.toml`. The only differences are in leftover files beside one library module, `MorseHessianDeterminant`, which Lean does not load. [Compared modules](provenance/source-match.txt)

On 17 December 2026 the whole package was built with Lake in a fresh clone of commit `7213491`. The [build instructions](../README.md#build-and-check) give the commands. All 5,793 modules compiled without errors or warnings, and `Check.lean` gave the expected output. Compiled files from this build record a different package name, so they are not byte-identical to the checked libraries.

[Check.lean](../Check.lean) prints the axioms of the nine theorems and the two examples. Each should list only `propext`, `Classical.choice` and `Quot.sound`.

Three separate AI reader sessions compared the statements with the manuscript, and a fourth read the proof. The project commissioner ratified the result, including the [statement conventions](STATEMENTS.md) and the differences from the manuscript's proofs.

To verify the package files on Linux, run `sha256sum --quiet -c SHA256SUMS` from the repository root.
