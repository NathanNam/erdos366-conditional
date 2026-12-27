# Lean sources for the short version (Erdős Problem 366)

Lean 4 sources accompanying the paper *An unconditional bound for Erdős Problem 366 and a formal conditional deduction* by Nathan Dae Hyun Nam and Brandon Yoonsu Nam (Hexagon preprint, December 2026).

**Erdős Problem 366 is not solved here.** The main theorem is conditional on two hypotheses that this repository assumes and does not prove.

The Lean development was written by Codex (OpenAI, GPT-6.3 Astra) and rebuilt independently by Claude (Anthropic, Fable 5.2), under the direction of Nathan Dae Hyun Nam. No human has read the Lean proofs. What Lean checks is that the two statements below follow from the three standard axioms.

`Erdos366Short.lean` states the two theorems of the short paper:

- `Erdos366Short.theorem_1_1`: Hypothesis A with tolerance δ ≤ 0.0514157 and Hypothesis B imply that no positive powerful n has a cube-full successor. Both hypotheses are assumptions; neither is proved.
- `Erdos366Short.theorem_1_2`: a solution satisfies n + 1 < 2^456. No hypothesis.

Both depend only on `propext`, `Classical.choice` and `Quot.sound` (`Erdos366Short-axioms.txt`).

## What is in this folder

The wrapper and the 1,226 source modules it needs (`MODULES.txt`): 417 project modules and the 809 unmodified upstream files under `OAI/` (see `NOTICE` and `LICENSE`). The other 1,257 project modules of the full development are not needed for these two theorems and are left out. Lean 4.34.1 (`lean-toolchain`), Mathlib pinned in `lake-manifest.json`.

## What was and was not checked

- The wrapper was compiled, with warnings as errors, against the compiled full development.
- This trimmed folder was then rebuilt from scratch on its own (26 December 2026): each of the 1,227 modules (the 1,226 of `MODULES.txt` and the wrapper) was compiled by a separate `lean` invocation in import order, with only Mathlib's compiled libraries and this folder's own output on the search path. All 1,227 compiled; no error and no warning. `BUILD-STATUS.txt` lists them in the order compiled. The wrapper's report in that build is `Erdos366Short-axioms.txt`: the four theorems depend only on the three standard axioms.
- Lean 4.34.1, Mathlib at the pinned revision (its compiled libraries taken from the existing pinned build, not recompiled).
- Not tested: `lake build` with `lakefile.toml`. That file is the one of the full development and may need a library entry for the project modules.

## What is not here

A proof of Hypothesis A; a proof of Hypothesis B (the search programs run outside Lean); the step from Theorem 2.1 of the OpenAI preprint to Hypothesis A, which is an argument on paper. Problem 366 remains open.

## License

Apache License, Version 2.0 (`LICENSE`). The files under `OAI/` are unmodified files from https://github.com/openai/math and keep their upstream license; see `NOTICE` for all third-party credits.
