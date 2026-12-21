# Verification

Compile the package and run its theorem checks from the repository root.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Check.lean
sha256sum --quiet -c SHA256SUMS
```

[Check.lean](../Check.lean) checks the nine declared theorems and requires their
axiom lists to be exactly `propext`, `Classical.choice`, and `Quot.sound`.
It also checks their elaborated declaration types, following the definitions
and implicit instance arguments they use, and rejects any dependency on a
bundled Tau Ceti declaration in those types. The proof bodies can use the bundled
library. The standalone statement modules build with the pinned Mathlib and its
dependencies.

The [examples](../Consumer.lean) compile in the default build. The theorem
statements were independently read against the manuscript.

The [module inventory](provenance/modules.json) records the origins and hashes
of the bundled Lean sources. The pinned versions are in
[lean-toolchain](../lean-toolchain) and [lake-manifest.json](../lake-manifest.json).
