# Erdős 701 in Lean

Lean 4.35.0 with mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

- [Challenge](Challenge.lean) freezes the target as a proposition.
- [Solution](Solution.lean) proves the target without importing Challenge.
- [Audit](Audit.lean) checks the public type and rejects any transitive axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
- [Specification audit](PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md) maps the proof and documents the sources.

```sh
lake exe cache get
lake build Challenge Solution Audit
lake env lean Audit.lean
lake env leanchecker --fresh Solution
```

The source check accepts an optional argument pointing to the upstream file:

```sh
python3 scripts/check-source.py /path/to/FormalConjectures/ErdosProblems/701.lean
```

The metadata is a local description. No authorship identity, external verification or registration is claimed by the metadata.
