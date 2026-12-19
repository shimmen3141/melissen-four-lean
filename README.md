# Melissen’s conjecture for four discs in Lean 4

**English** · [日本語](README.ja.md)

**Melissen's conjecture** concerns the area-maximization version of the **Malfatti problem**: does repeatedly placing a largest feasible disc maximize the total area of a packing of a given size? For four discs, this Lean 4 project formalizes the link between that sequential rule and Bence Hervay’s previously proved upper bound. In any nondegenerate Euclidean triangle, place a largest feasible disc in the remaining space, starting from the empty triangle. **Every choice in a tie can continue to four discs, and every such four-disc packing has maximum total area.** Discs have positive radii, may touch, and must have disjoint interiors.

This project is not a claim of priority for the four-disc mathematical result. The upper bound for all four-disc packings is [Bence Hervay's formal proof](https://github.com/bence-hervay/malfatti/tree/30eb1dcb9c8e720dace16f857a967b0f4d967ed0). The part formalized here identifies its fixed corner-chain value with the value of the actual sequential rule, including all ties and continuation. Hervay's pinned documentation already describes a paper argument for the relationship between the two; see [Scope and provenance](docs/PROOF.md#scope-and-provenance). Nothing here proves optimality for five discs or more.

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
