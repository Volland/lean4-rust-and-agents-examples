# aeneas-ring: the Chapter 12 ring buffer, proved against Charon + Aeneas output

`AeneasRing/Store.lean` is the unedited output of Charon and Aeneas run on
`code/store/src/ring.rs`. `AeneasRing/Proofs.lean` states the contract from
`examples/Examples/Ch12Ring.lean` (the hand-written model) against the
generated functions and proves it with the Aeneas Lean library (`step*`,
`scalar_tac`). There is no `sorry`.

The Rust source was **not modified**: Charon ran on the whole `store` crate
and started extraction from `crate::ring`.

## Versions

| Component | Version |
|---|---|
| Rust source | `code/store/src/ring.rs` at companion-repo commit `23ff40db844378779cf2c1f4837cf671a06698ab` (sha256 `36cb1cee5f546db5f7fb3253e450a4a235dc8c54eed246445def24e03ddf3d43`) |
| Aeneas | `b434e6e83413c88a359dd15a2068885ccc4744c2` (27 Nov 2026) |
| Charon | `d8d7ce8db0d39b017f79d139ecf838134e22c14e`, version 0.1.329 (the commit in Aeneas's `charon-pin`) |
| Rust toolchain for Charon | `nightly-2026-11-25` (`rustc 1.102.0-nightly (739adecd4 2026-11-24)`) |
| OCaml for Aeneas | 5.3.0 (opam switch `aeneas-5.3`), dune 3.25.0 |
| Lean | `leanprover/lean4:v4.36.0` (what the Aeneas Lean library pins) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (via Aeneas, tag `v4.36.0`) |

The generated `AeneasRing/Store.lean` has sha256
`1593eda8088c44c467bbbf5c0a945c94d58c8af0a50b258bd9eb5c9408c84a45`.

## Reproduce

Build the tools (outside the book repo):

```sh
mkdir -p ~/src/aeneas-tools && cd ~/src/aeneas-tools
git clone https://github.com/AeneasVerif/charon.git
git clone https://github.com/AeneasVerif/aeneas.git
git -C aeneas checkout b434e6e83413c88a359dd15a2068885ccc4744c2
git -C charon checkout d8d7ce8db0d39b017f79d139ecf838134e22c14e

# Charon (Rust part). The nightly comes from charon/rust-toolchain.
rustup toolchain install nightly-2026-11-25 --profile minimal \
  -c rustc-dev,llvm-tools,rust-src,rustfmt
(cd charon && make build-charon-rust)        # -> charon/bin/charon

# OCaml 5.3 switch with Aeneas's and charon-ml's dependencies
opam switch create aeneas-5.3 --packages ocaml-base-compiler.5.3.0
opam switch default                          # optional: keep your old default
ln -sfn ../charon aeneas/charon
opam install --switch=aeneas-5.3 -y --deps-only \
  ./aeneas/src/aeneas.opam ./charon/charon.opam ./charon/name_matcher_parser.opam

# charon-ml and Aeneas (plain dune; the Makefiles want GNU make 4)
eval $(opam env --switch=aeneas-5.3 --set-switch)
(cd charon && dune build)
(cd aeneas/src && dune build)                # -> aeneas/src/_build/default/main.exe
```

Extract and translate (on a copy of the crate, so `target/` and the `.llbc`
stay out of the companion repo):

```sh
cp -R <book>/code/store ~/src/aeneas-tools/work/store
cd ~/src/aeneas-tools/work/store
~/src/aeneas-tools/charon/bin/charon cargo --preset=aeneas --start-from 'crate::ring'
                                             # -> store.llbc
~/src/aeneas-tools/aeneas/src/_build/default/main.exe \
  -backend lean -dest <book>/examples/aeneas-ring/AeneasRing store.llbc
                                             # -> AeneasRing/Store.lean
```

Check the proofs:

```sh
cd <book>/examples/aeneas-ring
lake exe cache get     # Mathlib oleans
lake build
```

## What is proved

The specification (`Ring.cap`, `Ring.contents`, `Ring.Inv`) and the four
statements are the ones in `Examples/Ch12Ring.lean`, now about
`store.ring.Ring` and its generated functions:

```lean
theorem push_full (r : Ring) (x : Std.U64)
    (hfull : r.len.val = r.cap) :
    r.push x = ok (false, r)

theorem push_spec (r : Ring) (x : Std.U64) (h : r.Inv)
    (hfree : r.len.val < r.cap) :
    ∃ r', r.push x = ok (true, r') ∧ r'.Inv ∧
      r'.contents = r.contents ++ [x]

theorem pop_spec (r : Ring) (h : r.Inv)
    (hne : 0 < r.len.val) :
    ∃ r', r.pop = ok (some (r.contents.head!), r') ∧
      r'.Inv ∧ r'.contents = r.contents.tail

theorem pop_masked_not_fifo :
    ¬ ∀ r : Ring, r.Inv → 0 < r.len.val →
      ∃ r', r.pop_masked = ok (some (r.contents.head!), r') ∧
        r'.Inv ∧ r'.contents = r.contents.tail
```

`lake build` prints:

```
'AeneasRing.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AeneasRing.push_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'AeneasRing.pop_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AeneasRing.pop_masked_not_fifo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Differences from the hand-written model

- **Library.** `Result`, `Std.Usize`, `Std.U64` and `alloc.vec.Vec` come from
  the Aeneas Lean library. Its `Result` is an interaction tree (`ok`, `fail`,
  `div`), and the proofs do not evaluate it with `rfl` or `decide`. They first establish a Hoare
  triple `f ⦃ … ⦄` with `step*`, then turn it into the `= ok …` statement with
  `exists_ok_of_spec`.
- **`usize` width.** The Aeneas `Usize.max` is `2 ^ System.Platform.numBits - 1`,
  so it does not commit to 64 bits. The proofs hold on either width. The hand
  model fixed 2^64 - 1.
- **`push` writes through `IndexMut`.** The generated code calls
  `alloc.vec.Vec.index_mut` and applies the returned back function
  (`index_mut_back x`) instead of the model's `Vec.update`.
- **`pop_masked`'s `&`** is `lift (i &&& i2)`, and `buf.len() - 1` is a checked
  subtraction that cannot underflow here.
- **`Ring.cap`** is defined as `r.buf.val.length`, as in the model.
- **Counterexample.** `pop_masked_not_fifo` uses the same `full3` ring
  (capacity 3, holding `1, 2, 3`). It computes one masked pop with `step*`
  (`full3_pop_masked`) rather than by `decide`.
