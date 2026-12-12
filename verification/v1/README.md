# Recheck of the first public version

The [v1.0.0 release](https://github.com/czynb666/goldbach-19-8/releases/tag/v1.0.0) records the manuscript before further review. The commit is [917ab8e](https://github.com/czynb666/goldbach-19-8/tree/917ab8e0990237ef39e74cfa063057358eb8b291). No human verification of the proof is claimed.

## File comparison

On 12 December 2026 the three files were downloaded back from GitHub. The PDF and both ZIPs matched [SHA256SUMS](SHA256SUMS). Both ZIPs passed CRC checks. All 23 members of the source archive match their counterparts in the full archive. The PDF in the full archive matches the separate PDF. To repeat these comparisons, download the three named files into a directory and run this command from the repository root.

```sh
python3 verification/v1/check_release.py /path/to/downloads
```

A three-pass build from the extracted source ZIP with pdfTeX 1.40.28, shell escape disabled and `SOURCE_DATE_EPOCH=1797033600` reproduced the PDF byte for byte in the release environment. All six Python programs ran successfully in that extracted tree. Other TeX distributions can generate different PDF bytes.

## Lean recheck

In a fresh project directory containing the Lean sources from the downloaded complete ZIP, only the pinned external packages were reused. The four proof modules, the included Goldbach dependency and the integration file were rebuilt. The [inspection file](../../lean/checks/AuditV1.lean) imported the resulting library. [Its output](axioms.log) matches the 57 individual and five cross-module axiom reports from the release. To repeat it, copy the inspection file into the unpacked v1.0.0 `lean` directory and run the following there with the pinned toolchain.

```sh
lake exe cache get
lake build Goldbach19
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 AuditV1.lean
```

These comparisons test reproducibility. The analytic proof, including the passage from the large values to the hypotheses used in the Lean files, still needs mathematical review. See the [reading guide in Chinese](../../review/READING-zh.md).

## Separate finite checks on the frozen version

With the complete ZIP from the release, run `python3 verification/v1/logic.py /path/to/goldbach-19-8-complete.zip`. The script verifies the archive digest and checks the recorded declaration names. It also tests the sign of the phase, artificial prime sets, the full-row cap and the exponent inequality near equality. [Output](logic.log) is included. The script reads the ZIP without executing any code from it.
