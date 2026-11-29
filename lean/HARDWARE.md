# Cloud certificate verification

The heavy Li–Wang–Hu (LWH) kernel certificates were verified across several
Google Cloud Platform runs. K00–K15 were resumed from a checkpoint for the
512 GiB run, K16–K23 completed in one parallel group, and K24 completed in
the final group.

| Resource | Demonstrated configuration |
| --- | --- |
| Provider | Google Cloud Platform |
| Machine | `n2-custom-24-524288-ext` |
| Architecture | x86-64 |
| CPU | Intel Xeon, 2.80 GHz |
| vCPUs | 24 |
| RAM | 512 GiB |
| Storage | 100 GB balanced persistent disk |
| OS | Debian 12 |
| Swap | Disabled |
| Lean | 4.29.1 |
| Lake | 5.0.0-src+f72c35b |
| NumPy | 2.2.6 |
| Parallel workers | Up to 8 certificate targets per wave |
| Lean elaboration per worker | Single-threaded (`Elab.async false` in the certificate blocks) |

The 192 GiB configuration ran out of memory during parallel verification of
the heavier blocks. The 512 GiB configuration completed the remaining blocks.
512 GiB is a demonstrated capacity for this parallel schedule. The minimum
RAM requirement has not been established.

## Observed timings

| Measurement | Seconds |
| --- | ---: |
| K16–K23 parallel group, elapsed wall time | 3,950 |
| Sum of individual build durations in that group | 22,384 |
| K24, individual build duration | 2,206 |

The ratio of summed task durations to group wall time is about **5.67×**.
This measures observed overlap, without a serial baseline. Runtime and
memory use depend on hardware, concurrency and cache state. All 25 blocks
completed across the build runs. The [Linux build guide](BUILD.md) gives
an end-to-end reproduction procedure. The demonstrated measurements cover
the cloud certificate build.
