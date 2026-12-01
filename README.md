# The Spec Layer: Lean listings, chapter by chapter

The Lean 4 listings from **[Lean 4 for Rust Developers: the spec layer for agent-written code](https://leanpub.com/lean4rustandagents)** by Volodymyr Pavlyshyn. There is one file per chapter, and every file is compiled in CI.

The Rust, the C, the gate scripts and the running project (with `Spec/`, `Proofs/` and `Audit/` in one layout) are in the companion code repository: <https://github.com/Volland/lean4-rust-and-agents-code>.

## Run it

You need [elan](https://github.com/leanprover/elan). The `lean-toolchain` file pins Lean 4.36.0, and `lake` fetches it.

    lake build                                   # compiles every chapter
    printf 'add 5 7 1\nadd 1 7 2\nscan 1 5\n' | .lake/build/bin/store-model
    printf '4 4\n4\n' | .lake/build/bin/check-sort; echo $?   # 1: rejected

Open any file in VS Code with the Lean 4 extension to see each `#eval` and goal state in the infoview.

## Contents

| File | Chapter | What it shows |
|---|---|---|
| `Examples/Ch01Midpoint.lean` | 1 | The midpoint progress theorem; the agent's rounded-up version fails it |
| `Examples/Ch02Vocabulary.lean` | 2 | `Triple`, `Pattern`, `QueryError`, the `TripleStore` class, `inRange`, `rangeScan` |
| `Examples/Ch03Model.lean`, `Ch03Main.lean` | 3 | The executable reference model and its I/O shell (`store-model`) |
| `Examples/Ch04Proofs.lean` | 4 | Subtypes, a first induction, `isort_correct`, and the tidy-sort mutant rejected by `SortSpec` |
| `Examples/Ch05Scan.lean` | 5 | The range-scan spec: examples, soundness, completeness, and a mutant |
| `Examples/Ch06Laws.lean` | 6 | `SortedIndex` (an invariant as a field) and `LawfulStore` |
| `Examples/Ch06Refinement.lean` | 6 | `fastScan`, a binary-search scan over a `SortedIndex`, and the proof `fastScan_refines` that it returns what the spec's `scan` returns |
| `golden-trap/` | 8 | A separate Lake package: a hostile `instance` that redefines `+`. The naive golden check builds; the golden check in the book's design fails |
| `Examples/Ch09Fnv.lean` | 9 | The Lean spec of the FNV-1a hash the Rust FFI crate implements |
| `Examples/Ch10Certificates.lean`, `Ch10Main.lean` | 10 | `checkSort` and `checkScan` with their soundness proofs; `checkScan_store`, the store-level guarantee, and a sorted-but-incomplete index that the local checker accepts; the strict `check-sort` gate (rejects empty, truncated and extra input) |
| `Examples/AppendixK.lean` | Appendix K | The Lean answers to the Part I exercises |

Try the golden trap yourself:

    cd golden-trap
    lake build Audit.NaiveGolden   # builds: the attack gets through
    lake build Audit.Golden        # fails with a type mismatch: caught

## Status

- Every file above compiles on Lean 4.36.0, and CI checks this.
- There is no `sorry` anywhere. `isort_correct`, `checkSort_sound`, `checkScan_exact`, `checkScan_store` and `fastScan_refines` depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The files run `#print axioms` on the main theorems to show it.
- `Examples/Ch06Slice.lean` (Chapter 6): the pure core of a concurrent write buffer, with `step_conserves` and `put_logs_first` proved.
- `Examples/Ch12Ring.lean` (Chapter 12): a hand-written, Aeneas-style model of `store/src/ring.rs` with `push_spec`, `push_full` and `pop_spec` fully proved, and `pop_masked_not_fifo`. It needs nothing but Lean. The same theorems, plus the Chapter 1 midpoint, are proved against the real Charon and Aeneas output in the companion code repository's `verified/` package, next to the Rust they are about. That is where gate G4 regenerates the translation and checks the proofs are still about the current Rust; it used to live here as `aeneas-ring/`, where nothing could notice the Rust changing.
- Not here yet: the `Plausible` listings (Chapter 11, which need the `plausible` package) and the agent-prover examples (Chapter 13).

## Licence

MIT. See `LICENSE`. The code is MIT-licensed; the book's text is not.
