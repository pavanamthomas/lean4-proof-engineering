# lean4-proof-engineering

How I actually write Lean proofs: `have` / `suffices` / `calc`, controlled `simp`, `ring` and `linarith` with the hypotheses they need, induction, and the usual `Nat` / `Int` / `Rat` / `Real` traps. Every listed theorem is compiled. No `sorry`, `admit`, or custom axioms.

Intentionally false or ill-typed examples stay in comments.

## What is in the files

- propositional and quantifier reasoning
- structured proof design (`have`, `suffices`, `calc`, `refine`, `obtain`)
- controlled rewriting and simplification
- algebraic automation (`norm_num`, `ring`, `linarith`, `nlinarith`) with explicit nonzero, positivity, division, and coercion hypotheses
- induction and recursive definitions
- type-driven mistakes on `Nat`, `Int`, `Rat`, and `Real`
- paired automation-heavy and structured proofs of the same statement (`Robustness.lean`)
- reviewer repairs whose defective candidates stay in comments only

F09 (`not_not_iff`) uses `Classical.em`. The rest of `Foundations.lean` is constructive. There is no separate constructive-only target.

## Toolchain

| Item | Pin |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.0` (`lean-toolchain`) |
| mathlib | tag `v4.33.0`, revision `db584cd6d46c92f209a44c0f1c829460d327499d` (`lakefile.toml`, `lake-manifest.json`) |

These two pins must stay aligned.

Confirmed locally during construction: Lean 4.33.0, Lake 5.0.0, mathlib cache via `lake exe cache get`.

## Layout

```
ProofEngineering.lean
ProofEngineering/
  Foundations.lean                    propositional and quantifier cases
  StructuredProofs.lean               have / suffices / calc / refine
  Rewriting.lean                      rw, simp, simpa, ext, congr
  Algebra.lean                        ring, linarith, fields, positivity
  Induction.lean                      Nat / List induction and recursion
  TypeDrivenReasoning.lean            carriers, coercions, typeclasses
  Robustness.lean                     automation vs structured pairs
  ReviewerCases.lean                  defective comments + repaired theorems
CASE_INDEX.md
AUDIT_CHECKLIST.md
scripts/check_no_sorry.sh
scripts/build_and_check.sh
```

## Habits that actually matter here

- Prefer the current mathlib statement of a lemma over a restated weaker copy.
- Keep quantifier order, carriers, and hypotheses faithful to the intended claim.
- Use classical reasoning only when the goal is not constructive.
- Prefer `simp only` when the rewrite set should stay reviewable.
- Record nonzero, positivity, and divisibility hypotheses instead of hoping automation will invent them.
- Do not treat a short tactic proof as automatically better than a structured one, or the reverse.

`CASE_INDEX.md` lists every case with area, concept, Lean mechanism, failure mode, difficulty, and source file.

## Build

Install [elan](https://github.com/leanprover/elan):

```bash
lake exe cache get
lake build
```

```bash
bash scripts/check_no_sorry.sh
bash scripts/build_and_check.sh
```

CI runs the hole check, then `leanprover/lean-action@v1` with `build: true` and the mathlib cache. Nanoda is not enabled.

Do not edit `lake-manifest.json` by hand. Regenerate it with `lake update` only when intentionally changing a dependency pin.

## Limits

- A designed sample, not a formalization of a research paper.
- Several identities already exist in mathlib; they are re-proved here to exhibit tactic structure.
- `import Mathlib.Tactic` is used for tactic availability. Import footprints are larger than a minimal lemma set.
- Reviewer defective snippets are comments. They are not typechecked; the repaired theorems are.
- Lean and mathlib APIs move quickly. The pins above are the supported pair.
