# Unique normal forms for the extensional lambda calculus with surjective pairing

A Lean 4 proof that λβηSP, the untyped lambda calculus with β, η and surjective pairing, has
unique normal forms: two convertible normal forms are equal.

## Statement

The definitions are in [`SPEta/Statement.lean`](SPEta/Statement.lean): locally nameless
pre-terms with constants `D`, `F`, `S`, one-step reduction `Red` (β, `F (D t u) → t`,
`S (D t u) → u`, `D (F t) (S t) → t`, η, and their compatible closure), conversion `Conv`, and
normal forms `NF`, all in `namespace SPEta`. The theorem, in [`SPEta/Main.lean`](SPEta/Main.lean),
is

```lean
def UN : Prop := ∀ p q : PreTerm, NF p → NF q → Conv p q → p = q

theorem un : UN
```

`#print axioms SPEta.un` gives `[propext, Classical.choice, Quot.sound]`.

## Checking

```
lake exe cache get
lake build
lake comparator
```

`lake comparator` checks against [`Challenge.lean`](Challenge.lean) that `SPEta.un` proves exactly
that statement, over the same definitions, with only the three axioms above, and that Lean's kernel
and nanoda accept it ([`comparator.json`](comparator.json)). `Challenge.lean` imports only Mathlib
and copies the definitions of `SPEta/Statement.lean` verbatim.

## Layout

`SPEta/` has 66 files, about 16,700 lines. Start with `Statement.lean` (the definitions) and
`Main.lean` (the theorem and the two results it combines).

| Folder | Files | Contents |
|---|---:|---|
| `Syntax/` | 2 | substitution, free variables, size, congruence of `Conv` |
| `Labelled/` | 13 | labelled terms and their rules; normalization terminates and is confluent modulo an equivalence `∼` |
| `RProjection/`, `RProjectionPlus/` | 15 | a step commutes with normalization: lifting, substitution, developments with split rules |
| `PProjection/` | 11 | parallel duplication commutes with normalization |
| `Confluence/` | 12 | developments with duplication are Church–Rosser modulo `∼` |
| `Conversion/` | 2 | the labelled versions of convertible terms have `∼`-related reducts |
| `Approx/`, `ReadBack/` | 3 | from such reducts back to equality of normal forms, which gives `UN` |
| `Abstract/` | 1 | the valley lemma for a rewriting system with an invariant |
| `Generic/`, `Consistency/` | 5 | parallel β and η on λ-terms with indexed arguments; distinct variables are not convertible |

## Authorship

Directed by Maximiliano Onofre Martínez; the Lean code was written by Claude.
