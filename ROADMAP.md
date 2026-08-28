# Roadmap

`Foundations.not_not_iff` uses `Classical.em`. A constructive alternative for that specific goal is not on the list; removing classical logic from the whole corpus would be a different project.

`ReviewerCases.lean` has five repaired theorems with defective comments. The next reviewer row should be a tactic failure that *looks* closed — e.g. `simp` closing a goal whose statement drifted — not another copy of an existing algebra mistake.

`Robustness.lean` pairs automation-heavy and structured proofs. Additional pairs are welcome only when the automation path is genuinely shorter *and* harder to audit; otherwise the structured proof is enough.
