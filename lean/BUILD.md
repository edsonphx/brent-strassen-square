# Reproduce the Lean verification on Linux

These commands cover the complete Lean source build and transitive axiom audit
from a tagged source checkout. The [cloud report](HARDWARE.md) gives measured
results for the LWH certificate stage. This end-to-end Linux procedure has
been checked against the release tooling. Its full runtime has not been measured.

## Install the pinned toolchain and Python dependencies

On Debian 12, install Git, curl, CA certificates, Bash, build tools and Python
with venv support. Install [Elan](https://lean-lang.org/install/) using one of
the official installation methods. From the repository root run:

```bash
sudo apt-get update
sudo apt-get install -y git curl ca-certificates bash build-essential python3 python3-venv
export PATH="$HOME/.elan/bin:$PATH"

python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install 'numpy==2.2.6'

(cd lean && elan toolchain install "$(cat lean-toolchain)" && lake --version)
```

The pinned toolchain is Lean **4.29.1** and includes Lake **5.0.0-src+f72c35b**.
`lean/lake-manifest.json` pins Mathlib at
`5e932f97dd25535344f80f9dd8da3aab83df0fe6` and records the resolved transitive
dependencies. Use this manifest as shipped.

## Retrieve and verify the AlphaTensor catalogue

The driver automatically retrieves and SHA-256-checks the catalogue when
needed. To retrieve it explicitly from the pinned upstream revision, run:

```bash
catalogue_dir=lean/.lake/catalogue
catalogue=alphatensor_14236_factorizations.npz
mkdir -p "$catalogue_dir"
curl -fLsS "https://raw.githubusercontent.com/google-deepmind/alphatensor/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/nonequivalence/$catalogue" \
  -o "$catalogue_dir/$catalogue"
printf '%s  %s\n' \
  15d27e300a68868710c2f5824f7987b10e004c6d7de6a3e65ae35caf42ed06a3 \
  "$catalogue_dir/$catalogue" | sha256sum -c -
```

The release source includes all 341 generated catalogue modules. The driver
checks their hashes, verifies their contents against the original coordinates
and checks the rank-exclusion witnesses. It can regenerate the modules from
the pinned catalogue. Use `--npz PATH` to supply an existing copy.

## Prepare the Mathlib cache

```bash
LEAN_NUM_THREADS=1 python3 lean/tools/verify_all.py --cache --prepare-only
```

This runs the catalogue checks and uses `lake exe cache get` for the directly
imported Mathlib modules and their dependencies. The full command also supports
`--cache`. After a successful preparation, omit `--cache` to reuse the
downloaded dependencies without fetching them again.

## Build all proof modules and run the audit

From the repository root:

```bash
export PATH="$HOME/.elan/bin:$PATH"

LEAN_NUM_THREADS=1 python3 lean/tools/verify_all.py \
  --cache \
  --prioritize-proofs \
  --keep-going \
  --build-only \
  --log verification.log
```

`--build-only` selects the release's verification scope, including the audit
and skipping independent kernel replay. The driver builds 635 proof modules in
dependency order and compiles `Audit.lean` last. With `--keep-going`, failures
are reported, dependent modules are blocked, and a failed run exits nonzero.
Completed builds remain available to a subsequent run.

## Compile LWH certificates in bounded parallel groups

The sequential full command works with or without a prebuilt LWH checkpoint.
To finish the LWH certificates first, prepare Mathlib and then run:

```bash
LEAN_NUM_THREADS=1 python3 lean/tools/verify_all.py --cache --prepare-only
bash lean/tools/lwh/build.sh 1 0 24
```

The arguments are the number of workers (1–8) and the first and last block
indices, inclusive. The script warms the common imports, then submits up to
that many independent targets in a wave. The block sources disable
asynchronous elaboration. Start with one worker when memory is unknown and
increase the worker count only with sufficient headroom for the heaviest
blocks. The [cloud results](HARDWARE.md) describe the demonstrated
eight-worker configuration. After the blocks finish, run the complete
verification command above.

## Create and restore a checkpoint

From the root, create a checkpoint after all 25 blocks finish. Checkpoints
created locally may contain absolute paths in Lake logs and setup files.

```bash
tar -C lean/.lake/build -czf lwh-checkpoint.tar.gz \
  lib/lean/Brent/Generated/LWHKernelBlocks \
  ir/Brent/Generated/LWHKernelBlocks
sha256sum lwh-checkpoint.tar.gz > lwh-checkpoint.sha256
```

For an intermediate checkpoint, use the same command and record which
blocks had completed. For example, after K15 use
`bash lean/tools/lwh/build.sh 8 16 24` to resume on the demonstrated machine
after validating K00–K15.

Restore a trusted, hash-verified archive into the same source revision and
toolchain, using compatible Linux build dependencies. The published checkpoint
uses the same directory layout and omits diagnostic logs and setup files.
Prepare Mathlib and warm the shared imports before restoring:

```bash
sha256sum -c lwh-checkpoint.sha256
LEAN_NUM_THREADS=1 python3 lean/tools/verify_all.py --cache --prepare-only
(
  cd lean
  LEAN_NUM_THREADS=1 lake --rehash build +Brent.LWH.Kernel +Mathlib.Tactic.FinCases
)
tar -C lean/.lake/build --skip-old-files -xzf lwh-checkpoint.tar.gz
(
  cd lean
  printf '+Brent.Generated.LWHKernelBlocks.K%02d\n' {0..24} |
    xargs env LEAN_NUM_THREADS=1 lake --rehash --no-build build
)
```

Adjust `{0..24}` to the verified checkpoint range. Lake rejects stale
artifacts before any recompilation. If a validation fails, retain the original
checkpoint and rebuild the affected targets separately. For the release
archive, verify its checksum against `SHA256SUMS.txt` before substituting its
filename in the restore command.

## Standalone final axiom audit

Once the full dependency build is current, run:

```bash
cd lean

LEAN_NUM_THREADS=1 lake env lean \
  -o .lake/build/lib/lean/Audit.olean Audit.lean
```

The audit fails if a checked declaration depends on an axiom outside
`propext`, `Classical.choice` and `Quot.sound`. See the
[release audit](AXIOM_AUDIT.md) for the observed result.
