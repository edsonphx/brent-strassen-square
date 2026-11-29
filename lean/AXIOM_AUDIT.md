# Lean release verification and axiom audit

| Check | Result |
| --- | --- |
| Lean proof modules | All 635 built across the verification runs |
| Final `Brent.Section7` dependency build | 3,052 Lake jobs completed |
| Standalone `Audit.lean` | Compiled successfully |
| Allowed transitive axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Unexpected axioms or `sorryAx` in the audit | None |
| Independent kernel replay | Outside the release verification scope |

The proof inventory contains 636 modules including the standalone audit.
After the final Section7 correction, a Lake trace validation with
`--rehash --no-build` confirmed all 635 proof targets were up to date.
The standalone audit was checked against those existing artifacts. Its
551 output entries include 50 explicit `#print axioms` commands. The union
of transitive axioms in the outputs is exactly the allowlist above.

[PROOF_SHA256SUMS.txt](PROOF_SHA256SUMS.txt) records the SHA-256 of every
Lean module in the verification inventory, including the generated catalogue
and `Audit.lean`. The release tag identifies the repository commit containing
these files. The release asset checksums identify the packaged bytes.

[The claim-to-declaration map](AUDIT_TABLE.md) describes paper coverage and
historical development. The [catalogue source replay](Brent/Catalogue/SOURCE_REPLAY.md)
records the external check of the NPZ input. The [Linux guide](BUILD.md)
gives the build and audit commands, and the [cloud report](HARDWARE.md)
describes the heavy parallel certificate runs.
