#!/usr/bin/env python3
"""Reject any changed dependency commit or tracked source before verifying the proof."""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
PINS = {
    "malfatti": "30eb1dcb9c8e720dace16f857a967b0f4d967ed0",
    "mathlib": "d13f23b723b8a846827a245b89c10fc7d3f11612",
    "plausible": "118aa17ee84656b8bd727fef7c458ee8c833385c",
    "LeanSearchClient": "ddf04cf3949fa556442341e87d47f9f6e6074707",
    "importGraph": "e928b72544873815af278d38681b31c0293588e3",
    "proofwidgets": "106ff4fafc74ef4ac99d81dbf3ab399118f497a5",
    "aesop": "355695d523e41d0554926416cba2a2b3544fbbc9",
    "Qq": "6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259",
    "batteries": "f2effa3d803fda822b1f97b806c47cf2adfbcbc2",
    "Cli": "e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204",
}


def git(directory: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def check() -> None:
    expected_toolchain = "leanprover/lean4:v4.34.1"
    if (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() != expected_toolchain:
        raise ValueError("The toolchain pin changed.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    if manifest.get("packagesDir") != ".lake/packages":
        raise ValueError("Unexpected Lake packages directory.")
    packages = {row["name"]: row for row in manifest["packages"]}
    if (
        len(packages) != len(manifest["packages"])
        or {name: row.get("rev") for name, row in packages.items()} != PINS
        or any(row.get("type") != "git" for row in packages.values())
    ):
        raise ValueError("An unexpected package or revision was found in the Lake manifest.")
    if packages["malfatti"].get("subDir") != "lean":
        raise ValueError("The pinned Malfatti Lean package subdirectory changed.")
    for name, revision in PINS.items():
        package = ROOT / ".lake" / "packages" / name
        if git(package, "rev-parse", "HEAD") != revision:
            raise ValueError(f"{name}: checkout does not match its pinned revision.")
        if git(package, "status", "--porcelain", "--untracked-files=no"):
            raise ValueError(f"{name}: dependency tracked source has local modifications.")
    print(f"{len(PINS)} pinned dependency checkouts match the manifest and have clean tracked sources.")


if __name__ == "__main__":
    try:
        check()
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError) as err:
        sys.exit(str(err))
