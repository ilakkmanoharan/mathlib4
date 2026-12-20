# Four-block depth-20 kernel verification — research review candidate

The reproducible complete certificate is public in [LemmaPilot-evidence PR #1](https://github.com/ilakkmanoharan/LemmaPilot-evidence/pull/1). The complete Lean 4.33.1 / pinned Mathlib replay succeeded on 2026-12-19 CST: 1,024 leaf certificates, 256 batches, 32 distributed jobs, and final root assembly. [Final assembly log](https://github.com/ilakkmanoharan/LemmaPilot-evidence/actions/runs/50556641115/job/156001454282).

```text
'CollatzFourBlocks.strictExactCertificate20' depends on axioms: [propext, Classical.choice, Quot.sound]
'CollatzFourBlocks.strictExactMinimum20' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS strict depth-20 kernel axiom audit
```

The exact least integer for surviving 20 aligned five-step expanding blocks is 3,192,207,524,617,274,395. This finite result does not prove universal escape or the Collatz conjecture. Independent numerical value credited to @jswiergo.

The adjacent `FourBlockDepth20KernelReview.lean` was compiled locally with the pinned Mathlib revision; it contains the witness and general soundness/assembly lemmas, not the generated exhaustive certificate. The entire strict certificate and replay scripts remain in the public research repository, where reviewers can inspect and reproduce the verified result. This branch is a private-to-the-contributor review workflow in a public fork, not an upstream Mathlib PR and not an assertion of upstream acceptance. OpenAI assisted formalization and writing. Human review and a human-written PR description are needed before an upstream proposal.
