# Erdős Problem #699: Shifted-Residue General-(i, j, p, k, r) Lean 4 Formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25814259.svg)](https://doi.org/10.5281/zenodo.25814259)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Self-contained, **Mathlib-free** Lean 4 formalization of **Erdős Problem #699** and the strict Erdős–Szekeres strengthening (`p > i`) for all shifted-residue prime-power families `p^k | (n - r)` with `0 <= r < i < j < p` and `2j <= n`.

- **6 theorems**, proved from first principles via a 4-line Pascal recurrence, binomial absorption, and Euclid's lemma.
- **Core axioms only:** `[propext, Quot.sound]` (0 warnings, 0 errors).
- **Independent mechanical verification:** Passed Palomar mechanical verification (run `52594699044`).
- **Methodology disclosure:** Human-supervised formalization combining external advisory proof drafting with deterministic zero-LLM Lean 4 kernel verification (UNA-1).
- **Prior-art attribution:** Erdős–Szekeres `[ErSz78]`, `[Le26]`, `[Sh26]`, and Jarett Dunn `[Du26]` (`staccDOTsol` commit `1515bae`).
