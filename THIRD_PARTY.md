# Third-party code and attribution

The build fetches dependencies independently at the revisions in [lake-manifest.json](lake-manifest.json). No third-party source tree, cached build products, binaries or private data are distributed with this repository. Each dependency keeps its own license files and notices in its checkout. This inventory does not license the local proof code.

## Main mathematical dependency

The four-disc upper bound is Bence Hervay's `Malfatti.Statement.euclideanMelissen_four`, imported from [bence-hervay/malfatti](https://github.com/bence-hervay/malfatti/tree/30eb1dcb9c8e720dace16f857a967b0f4d967ed0/lean). The code uses the original proof and original definition by Lake dependency rather than copying, modifying, or relicensing either. The pinned repository declares Apache-2.0 in its root LICENSE; that file is retained untouched when fetched. For the proof distinction and credit, see [Proof plan](docs/PROOF.md#scope-and-provenance).

## Lake source dependencies

| Package | Verified pin / upstream license | Declared license |
| --- | --- | --- |
| `malfatti` | [`30eb1dcb9c8e` / license](https://github.com/bence-hervay/malfatti/blob/30eb1dcb9c8e720dace16f857a967b0f4d967ed0/LICENSE) | Apache-2.0 |
| `mathlib` | [`d13f23b723b8` / license](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/LICENSE) | Apache-2.0 |
| `plausible` | [`118aa17ee846` / license](https://github.com/leanprover-community/plausible/blob/118aa17ee84656b8bd727fef7c458ee8c833385c/LICENSE) | Apache-2.0 |
| `LeanSearchClient` | [`ddf04cf3949f` / license](https://github.com/leanprover-community/LeanSearchClient/blob/ddf04cf3949fa556442341e87d47f9f6e6074707/LICENSE) | Apache-2.0 |
| `importGraph` | [`e928b7254487` / license](https://github.com/leanprover-community/import-graph/blob/e928b72544873815af278d38681b31c0293588e3/LICENSE) | Apache-2.0 |
| `proofwidgets` | [`106ff4fafc74` / license](https://github.com/leanprover-community/ProofWidgets4/blob/106ff4fafc74ef4ac99d81dbf3ab399118f497a5/LICENSE) | Apache-2.0 |
| `aesop` | [`355695d523e4` / license](https://github.com/leanprover-community/aesop/blob/355695d523e41d0554926416cba2a2b3544fbbc9/LICENSE) | Apache-2.0 |
| `Qq` | [`6a489d9af5d0` / license](https://github.com/leanprover-community/quote4/blob/6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259/LICENSE) | Apache-2.0 |
| `batteries` | [`f2effa3d803f` / license](https://github.com/leanprover-community/batteries/blob/f2effa3d803fda822b1f97b806c47cf2adfbcbc2/LICENSE) | Apache-2.0 |
| `Cli` | [`e92c9f15fdfa` / license](https://github.com/leanprover/lean4-cli/blob/e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204/LICENSE) | MIT |

## Toolchain and CI

- [Lean 4.34.1 (Apache-2.0)](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/LICENSE). The upstream binary distribution contains its own intact `LICENSE` and `LICENSES` notices for bundled components.
- [GitHub actions/checkout (MIT)](https://github.com/actions/checkout/blob/de0fac2e4500dabe0009e67214ff5f5447ce83dd/LICENSE), fetched by GitHub Actions at the workflow's commit pin; no action source is bundled.
