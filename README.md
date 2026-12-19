# Melissen’s conjecture for four discs in Lean 4

**English** · [日本語](README.ja.md)

**Melissen’s conjecture** concerns the area-maximization version of the **Malfatti problem**: whether a greedy procedure—repeatedly placing a largest feasible disc—always maximizes the total area for a given number of discs. For four discs ($n = 4$), this Lean 4 project formalizes the connection between that sequential greedy rule and Bence Hervay’s previously established upper bound.

We consider any nondegenerate Euclidean triangle, starting with no discs placed and adding a largest feasible disc in the remaining space at each step. All discs have positive radii and lie within the triangle; they may touch each other or the boundary, but their interiors must remain disjoint. **Under these rules, every tie-breaking choice can be extended to four discs, and every resulting four-disc packing achieves the maximum possible total area.**

This project does not claim priority for the four-disc mathematical result. The upper bound for all four-disc packings comes from [Bence Hervay's formal proof](https://github.com/bence-hervay/malfatti/tree/30eb1dcb9c8e720dac16f857a967b0f4d967ed0). This repository formalizes the remaining link: proving that the actual sequential greedy rule—accounting for all ties and continuation—attains that same optimal corner-chain value. Hervay’s pinned documentation already outlines a paper argument for this relationship; see [Scope and provenance](docs/PROOF.md#scope-and-provenance) for details. Optimality for five or more discs ($n \ge 5$) is outside the scope of this project.

![An equilateral triangle with one central disc of radius 1 labelled 1 and three separate corner discs of radius 1/3 labelled 2, 3, and 4.](docs/figures/greedy-four-equilateral.svg)

*Example in an equilateral triangle: the incircle comes first. Discs 2–4 have equal radii; their labels show one possible order.*

## Read the proof

| File | Role |
| --- | --- |
| [Proof/Statement.lean](Proof/Statement.lean) | Euclidean definitions and the strong four-disc claim; no contact assumptions in feasibility, choice or optimality. |
| [MelissenFour.lean](MelissenFour.lean) | Public entry point and the unconditional theorem `MelissenStatement.melissen_four_totalStrong_verified`. |
| [Proof/G4FourthStep.lean](Proof/G4FourthStep.lean) | The true fourth step, both geometric cases, and continuation. |
| [Proof/G4FourValue.lean](Proof/G4FourValue.lean) and [Proof/G4HervayValue.lean](Proof/G4HervayValue.lean) | All tie branches give the same best-chain area; exact equality with the upstream value. |
| [Audit.lean](Audit.lean) | Independently states the feasibility and optimum conditions; rejects unexpected transitive axioms in Lean itself. |

Start with the [formal statement explained](docs/STATEMENT.md) or the [proof plan](docs/PROOF.md).

## Build and verify

Prerequisites: Git, Python 3, Bash and the official Lean **4.34.1** toolchain. On Linux and WSL, use [elan](https://github.com/leanprover/elan) with the checked-in `lean-toolchain`, or put the `bin` directory of the [official 4.34.1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.34.1) first on `PATH`. Start in the checkout root:

```sh
lean --version
bash scripts/check.sh
```

The script uses `lake-manifest.json` without refreshing it, verifies the ten pinned checkouts, fetches the corresponding official mathlib cache, and builds the pinned upstream theorem, the public entry point and the standalone audit. The first build fetches Git dependencies and can take several minutes or longer, depending on the machine, to check the upstream certificates. Do not run `lake update` for a reproduction. For a dependency source build rather than a mathlib cache fetch, use a fresh checkout and run `MELISSEN_MATHLIB_CACHE=0 bash scripts/check.sh`; allow considerably more time and disk space. The verified configuration uses the official cache, not an independent source rebuild of mathlib.

Both the upstream and composed theorem have only the standard Lean axiom dependencies `propext`, `Classical.choice` and `Quot.sound`. The audit fails for `sorryAx` or any additional named assumption. See [third-party dependencies](THIRD_PARTY.md) for exact pins, attribution and license links.

The original materials are licensed as Apache-2.0. See [LICENSE](LICENSE), [credits and AI disclosure](CREDITS.md), and [CITATION.cff](CITATION.cff).
