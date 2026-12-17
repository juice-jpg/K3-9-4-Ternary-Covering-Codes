# Mathlib statement of the ternary lower bound

[Lower15Mathlib.lean](Lower15Mathlib.lean) proves `K3.lower15_mathlib`:

```lean
∀ C : Finset (Fin 9 → Fin 3),
  (∀ x : Fin 9 → Fin 3, ∃ c ∈ C, hammingDist x c ≤ 4) → 15 ≤ C.card
```

This excludes coverings of size at most 14. It does **not** construct a
15-word cover or prove equality. The original Lean 4.19.0 proof, its
verifier and its dependency graph are unchanged. The new theorem is a
direct application of a proved transfer lemma to `K3.lower15`.

## How to inspect the statement

[TypeMatch.lean](TypeMatch.lean) uses `Iff.rfl` against
`LeapsInBounds.CoveringCode.LowerBound 3 9 4 15`. This test has no import
from the external proof. It can be run separately in a built Leaps
checkout with its own toolchain, from the Leaps `formal` directory:

```sh
lake env lean /absolute/path/to/bridge/TypeMatch.lean
```

This compares statements, not proofs. For a check of the actual proof,
follow the next section. The external proof uses Lean 4.19.0, **not**
the Leaps 4.36.0 toolchain.

## Reproduce the external proof

Use a Linux or WSL checkout (LF line endings), Python 3.11+, the official
Lean 4.19.0 binary (commit `6caaee842e9495688c1567e78c0e68dbb96942aa`),
and clean checkouts of:

* [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b),
  with the dependencies pinned in its manifest and the relevant Mathlib
  objects built or fetched from the official cache;
* [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/8c54c102b7c0d1c073725987d04f6acb4a871903/formal/LeapsInBounds/Statements/CoveringCode.lean),
  commit `8c54c102b7c0d1c073725987d04f6acb4a871903`. Only this
  unmodified statement file is read; the bridge checker verifies its hash.

Set `LEAN` to the **actual** Lean binary, not an elan shim. Set `MATHLIB`
and `LEAPS` to the absolute paths to those two checkouts. For example,
to fetch the Mathlib objects using the matching Lake toolchain:

```sh
(cd "$MATHLIB" && lake exe cache get Mathlib.InformationTheory.Hamming \
  Mathlib.Algebra.BigOperators.Fin Mathlib.Data.List.OfFn)
```

From the root of this repository, with a fresh cache and no existing
`checked.json`, run:

```sh
sha256sum --quiet -c INTEGRITY.sha256 &&
sha256sum --quiet -c bridge/SHA256SUMS &&
python3 -I -B verify_graph.py "$LEAN" LowerFifteen FjordSummary \
  --workers 2 --cache fresh --budget 1200 --resume --receipt checked.json &&
python3 -I -B bridge/check.py "$LEAN" "$MATHLIB" "$LEAPS" fresh checked.json
```

The main proof has 3,874 modules; the separate count summary adds 11.
Allow hours for a cold replay. The graph verifier issues soft checkpoints;
only resume with a cache from your own run. If the graph has already
finished, rerun just the last command with its cache and receipt. Never
substitute someone else's compiled objects or a historical receipt.

[check.py](check.py) runs the original record audit and checks the
compiled object hashes against that replay's receipt. For Lean 4.19,
it makes a temporary copy of the pinned 4.36 statement, dropping only
`module`, the `public` import modifier and `@[expose] public section`.
It changes no definitions. It compiles the statement comparison, transfer
lemma and final theorem, then checks the **actual theorem** directly at
the Leaps type and restricts its reported axioms to `propext`,
`Classical.choice` and `Quot.sound`. This is a project-side replay with
the standard Mathlib dependencies, not independent verification by Leaps.

## Proof idea

A smaller covering extends to 14 distinct words. In any such covering,
each symbol occurs at least four times in every coordinate. Some two
four-row symbol classes in different coordinates must intersect in at
most one row. If disjoint, a third coordinate forces a pair meeting in
one row. For a singleton intersection, fixing the two symbols projects
the covering to one radius-4, six radius-3 and seven radius-2 balls in
seven dimensions. The projected multiplicity constraints and Lean's
finite case analysis exclude that possibility. See
[LowerFifteen.lean](../proof/LowerFifteen.lean) for the final deductions.

[K3FinsetBridge.lean](K3FinsetBridge.lean) transfers that result. It
encodes each word as a base-three number with leading zeroes, proves
surjectivity by decoding and proves equality of the recursive distance
with Mathlib's Hamming distance by induction. Mapping this encoding over
`C.toList` preserves length, so the original lower bound on the list is
a lower bound on the cardinality of `C`.
