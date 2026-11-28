# Square-to-Preceding-Prime Gap: Partial Lean Formalization and Certified Counterexample

*A Lean formalization of structural results and a certified counterexample to the coefficient-2 bound.*

**Judicael Brindel** · [ORCID](https://orcid.org/0009-0007-4590-9874) · [Paper & complete archive](https://doi.org/10.5281/zenodo.24507753)

---

## Overview

For an integer `n ≥ 2`, let `k(n)` be the distance from `(n+1)²` to the largest prime strictly below that square.

This repository accompanies **version 4** of *On the Gap Between Perfect Squares and the Nearest Prime Below: A Revised Logarithmic Bound Conjecture*. It contains the Lean proofs, the pinned project configuration, and the historical compilation log.

> **Scope:** the structural results and the counterexample to coefficient 2 are proved in Lean. The coefficient-4 conjecture remains open; the four-billion numerical scan is not formalized here.

[Build the project](#build-the-project) · [Verified results](#verified-results) · [Certified counterexample](#certified-counterexample) · [Compilation record](#compilation-record) · [Assistance](#assistance)

## Build the Project

### Requirements

Install **Git** and [**Elan**, the Lean toolchain manager](https://github.com/leanprover/elan). Ensure that `lean` and `lake` are available in your terminal. Downloading the toolchain and dependencies requires an Internet connection; Mathlib may require several gigabytes of disk space.

| Component | Pinned version |
| :--- | :--- |
| Lean | `4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

### Check and build

Open a terminal in the repository root—the directory containing `lakefile.toml`—and run:

```bash
lake exe cache get
lake env lean Brindel.lean
lake build
```

These commands retrieve dependencies and their compilation cache, check the source file directly, and build the `Brindel` library.

Keep `lean-toolchain` and `lake-manifest.json` unchanged to reproduce the tested configuration. Dependencies, cached build outputs, and Lean executables are not bundled in this repository.

## Verified Results

The proofs are contained in [`Brindel.lean`](Brindel.lean).

| Result | Lean declaration |
| :--- | :--- |
| Primality of the preceding prime | `precedingPrime_prime` |
| Maximality among primes below the square | `le_precedingPrime` |
| Parity of the downward gap | `gap_parity` |
| Oddness of consecutive signed differences | `consecutive_signed_difference_odd` |
| Necessary residue conditions modulo 6 | `gap_mod_six_table` |
| Exclusion of perfect-square gaps | `gap_not_square` |
| Exact gap at the counterexample | `counterexample_gap` |
| Refutation of the universal coefficient-2 bound | `coefficientTwo_refuted` |

All declarations listed above are in the `Brindel` namespace. The residue conditions are necessary conditions, not a claim that every allowed residue is attained.

## Certified Counterexample
The exact computation refutes the coefficient-2 bound proposed in the [original conjecture](https://doi.org/10.5281/zenodo.24483973); the revised coefficient-4 bound remains conjectural.

At **`n = 582942622`**, the original coefficient-2 bound fails:

```text
(n+1)²          = 339822101710120129
Preceding prime = 339822101710119311
k(n)            = 818

2 ln²(n+1) < 818 = k(n)
```

The certificate establishes all three parts needed for the refutation:

1. **Primality** — a recursive Lucas certificate proves that the candidate is prime.
2. **Nearestness** — explicit proper divisors certify that all 817 integers between the candidate and the square are composite.
3. **Strict violation** — an exact exponential-series argument proves the logarithmic inequality, without floating-point comparisons.

## Limits of the Formalization

**The assertion `k(n) < 4 ln²(n+1)` for every `n ≥ 2` is not proved.** The declaration `CoefficientFourConjecture` defines a proposition; it is neither an added axiom nor a proved theorem.

The following are also outside the scope of this Lean project:

- the exhaustive numerical scan through four billion;
- the paper's probabilistic model.

The numerical programs, data, and paper are available in the [complete Zenodo archive](https://doi.org/10.5281/zenodo.24507753).

## Compilation Record

[`build.log`](build.log) records an actual local execution on **24 November 2026**, using Lean 4.36.0.

| Check | Recorded result |
| :--- | :--- |
| `lake env lean Brindel.lean` | Exit status **0**; no errors or warnings |
| `lake build` | Exit status **0**; library build successful |
| Nine `#print axioms` checks | Only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` |
| Deliberately corrupted certificate | Rejected with exit status **1**, as expected |

This is a historical compilation record, not a new run performed when preparing this repository or a substitute for independent reproduction.

<details>
<summary><strong>Why the log also contains an error and mentions sorryAx</strong></summary>

A negative test replaced a divisor with zero in a temporary copy named `RejectedCertificate.lean`. Lean rejected that certificate, as intended.

The `sorryAx` entries in that failed test are Lean's error-recovery placeholders. They do not occur in the accepted original file's axiom reports. The corrupted copy is not included in this repository.

</details>

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [`Brindel.lean`](Brindel.lean) | Definitions, proofs, and axiom checks |
| [`lakefile.toml`](lakefile.toml) | Lake project configuration and Mathlib dependency |
| [`lean-toolchain`](lean-toolchain) | Exact Lean toolchain version |
| [`lake-manifest.json`](lake-manifest.json) | Pinned dependency revisions |
| [`build.log`](build.log) | Historical compilation and negative-test log |
| [`.gitignore`](.gitignore) | Exclusions for dependencies and local build outputs |
| [`README.md`](README.md) | Project documentation and assistance disclosure |

The four project files and the log are **byte-for-byte copies** of those in the v4 archive. This README and `.gitignore` were added for the GitHub repository.

## Assistance

**Academia Co-scientist (Academia.edu)** assisted with drafting the paper, developing the Lean formalization, preparing the verification work, and writing this README.

This assistance is disclosed for transparency. It does not constitute independent validation of the conclusions by Academia.edu. Formal verification applies to the theorems actually accepted by Lean, within the scope stated above.
