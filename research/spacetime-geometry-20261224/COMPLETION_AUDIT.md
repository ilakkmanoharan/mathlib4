# SpacetimeGeometryLab completion audit — 2026-12-24

All 15 scoped PRs were reviewed with AI assistance and squash-merged. Independent expert review remains pending. These are restricted mathematical models, analytical reductions and controlled numerical experiments, not a proof of the Einstein equations, physical wormhole traversability, fractal spacetime or new physical dimensions. No custom axioms or sorryAx reported in the checked declarations. Lean 4.19.0: 8 modules, 17 theorem declarations; numerical suites: 17 tests (8 wrinkle, 6 spectral, 3 lens). CI was checked per source PR, not as a fresh downstream build.

## Merged work and verification

- SG-05 — Einstein–Rosen embedding has a minimum throat: [PR #1](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/1); merge `81f7c68e2992b6977c7f2a1f5b704a9151464147`; source head `aff0e733a8f62b3e69bc8ccf244daa06e2b5a7be`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661688521).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG05_Throat.lean; 'SG05.minimum_radius' depends on axioms: [propext, Quot.sound]; 'SG05.attained_throat' depends on axioms: [propext]; 'SG05.zero_offset_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- SG-03 — Finite metric comparison and distance distortion: [PR #2](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/2); merge `9606809f071b357ea4181988128a2a00cb088907`; source head `6b9cced14701a2525b786011a64826076b38c657`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661700963).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG03_MetricComparison.lean; 'SG03.scaled_sum_upper' depends on axioms: [propext]; 'SG03.scaled_monotonic' does not depend on any axioms
- SG-02 — Sinusoidal wrinkle length and asymptotic bound: [PR #3](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/3); merge `701b84533bf1e48374504e8294a7c32b6b75e8d5`; source head `88ef2356517e3273671b35c2defedc86477840e3`; analytical review only (no applicable CI).
- SG-04 — Schwarzschild horizon algebra and sign regimes: [PR #4](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/4); merge `1b22a67a072eb0b58b043e65111aa60aec8189a1`; source head `6fe16bf201a8d4a8050bf344348ed655d691c4ad`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661723539).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG04_Horizon.lean; 'SG04.horizon_zero' depends on axioms: [propext, Classical.choice, Quot.sound]; 'SG04.exterior_positive' depends on axioms: [propext, Quot.sound]; 'SG04.interior_negative' depends on axioms: [propext, Quot.sound]
- SG-07 — Throat shape does not imply a black-hole horizon: [PR #5](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/5); merge `7733c5f52be7c2aa27f149f1c5177d77a525e4ff`; source head `5261c770014831313bdc6ef0cc20b75b21a67301`; analytical review only (no applicable CI).
- SG-06 — Spatial bridge versus future-directed causal reachability: [PR #6](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/6); merge `67ff25f60c8544162055d3697218587271f529ed`; source head `6d3ab32b3fa61e987f5d74eb4cb144b98068205d`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661682489).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG06_CausalReach.lean; 'SG06.rank_monotone' does not depend on any axioms; 'SG06.no_downward_path' depends on axioms: [propext, Quot.sound]; 'SG06.null_coords_monotone' depends on axioms: [propext]; 'SG06.no_exterior_crossing' depends on axioms: [propext, Quot.sound]
- SG-01 — Projection versus intrinsic path length: [PR #7](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/7); merge `fde8583e9cb3b120add29de4d446b48eed419caf`; source head `af21ac0fe0777e9bfb4a6bc8e7fdfcab41a73c72`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661719418).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG01_Projection.lean; 'SG01.polygonal_projection_bound' depends on axioms: [propext, Quot.sound]
- SG-10 — Dimension stability under nonsingular metric changes: [PR #8](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/8); merge `e633736124956f69ec4d6ccd2d31f7ba5cde9210`; source head `74a1c124a5c3e1393b0c5f518287e2a9d7d75290`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661716949).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG10_Dimension.lean; 'SG10.coordinate_count' depends on axioms: [propext]
- SG-09 — Recursive metric distortion and product control: [PR #9](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/9); merge `e6869fa07921cd3baddd3bf26d4b4364dfe3ede9`; source head `4584410e624eef808156636c31fb209a19104985`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661691977).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG09_RecursiveDistortion.lean; 'SG09.finite_growth_bound' depends on axioms: [propext]; 'SG09.variable_growth_bound' depends on axioms: [propext]
- SG-08 — Traversability, flare-out and null energy condition: [PR #10](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/10); merge `173315a7eee8fc7a6e071cb501a927b42d96f146`; source head `bc4d070628b851cca94396e6d1a0217d81fca288`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661689703).
  - Evidence: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release); Checking LeanProofs/SG08_Flareout.lean; 'SG08.flareout_negative_numerator' depends on axioms: [propext, Quot.sound]
- SG-12 — Scale-dependent spectral dimension of multiscale metric models: [PR #11](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/11); merge `8dd8cba8b5735f1c6a4d416f4428d337e11dc7f4`; source head `da515de790907e5d5f5bbde0fcf8a4bddb8b9b3b`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661667041).
  - Evidence: Ran 6 tests in 0.005s
- SG-11 — Singular dimension collapse versus smooth wrinkles: [PR #12](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/12); merge `f554dfabd3873890d797bad087343adc01a1466c`; source head `ca59602e49fcd8b2646118672abcdd2375926acb`; analytical review only (no applicable CI).
- SG-13 — Lensing, gravitational delay and geometry identifiability: [PR #13](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/13); merge `ec0b792174c0605e42f972607bd0fc00c07ad640`; source head `c95cce6c6d9ca2450d2d165ac17a9a916600300d`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661695748).
  - Evidence: Ran 3 tests in 0.000s
- SG-15 — Wrinkle arc-length experiment and reproducible tests: [PR #14](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/14); merge `17a77fe719ea45d1dca785939419c231163208d1`; source head `648242350c25fcc85c171ac22bbadd2ae0d11566`; [CI success](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/actions/runs/51661676055).
  - Evidence: Ran 8 tests in 0.008s
- SG-14 — Cosmological proper distance and slice dependence: [PR #15](https://github.com/ilakkmanoharan/SpacetimeGeometryLab/pull/15); merge `bfa2fd08d625258df221de2d7370a52b26215ec2`; source head `676f0551333981e0818926265c6bae1688659b37`; analytical review only (no applicable CI).

## Scope and remaining questions

- SG-06: order obstruction in two null coordinates; application to eternal Schwarzschild is analytical, not a formal spacetime theorem.
- SG-08: integer sign lemma and analytical radial-null Ricci/NEC derivation, not proof of traversable astrophysical wormholes.
- SG-09: finite variable multiplier theorem and analytical summable-budget argument; metric-limit regularity needs separate work.
- SG-12: compact periodic graph toy model, with short-axis crossover against square controls; fractal curvature and continuum gravity remain open.
- SG-13: thin-lens mass-sheet degeneracy; identifiability with independent external constraints remains open.
- Continuous differential geometry, causal structure, spectral geometry and physical observation claims require additional formalization and independent review.

Run from this bundle directory: `bash scripts/check-lean.sh` (Lean toolchain installed); `python -m unittest discover -s experiments -p 'test_*.py'`.

## Source manifest

- `LeanProofs/SG05_Throat.lean` — Git blob `530ea8172a6f734eb5b929e97ae62d74b4d907c4`
- `LeanProofs/SG03_MetricComparison.lean` — Git blob `b8b221d59a03e46f259112959bcda1eca73673b4`
- `research/tasks/SG02_Sinusoidal_Length.md` — Git blob `b52a39e633b403196804ff9410aab42b1d1eec4b`
- `LeanProofs/SG04_Horizon.lean` — Git blob `804911d91dae533ef6d2b79f4f9414d2c5889248`
- `research/tasks/SG07_Throat_Counterexample.md` — Git blob `4d116f7ffef74e0d4d3cab22e06fcf09fbae376d`
- `LeanProofs/SG06_CausalReach.lean` — Git blob `a63f72b2b050443b08ab4677c6c213f64fd6d942`
- `LeanProofs/SG01_Projection.lean` — Git blob `e0d48b817f4bf88678e72bf82f8a4d330ef7e353`
- `LeanProofs/SG10_Dimension.lean` — Git blob `858133dd6bafaf87c5057600819639bd32901901`
- `LeanProofs/SG09_RecursiveDistortion.lean` — Git blob `303c86d743e6b112308856ac43672178987e2d06`
- `research/tasks/SG08_Flareout_NEC.md` — Git blob `2f8ee6924ba41475ea062deb84943d83fc07bdde`
- `research/tasks/SG12_Spectral_Dimension.md` — Git blob `752d12e71669484ec64ad73000c93ed891ce0cec`
- `research/tasks/SG11_Dimension_Collapse.md` — Git blob `4b6c324e461085948e98c29d60404cb05ceb8565`
- `research/tasks/SG13_Lensing_Delay.md` — Git blob `bfc934b9b01ae0266e48051d0e554f6c2289da8f`
- `experiments/test_wrinkles.py` — Git blob `2cab0939f65070bd8245c90a33555a8fb518df00`
- `research/tasks/SG14_Cosmological_Distance.md` — Git blob `fccadbe6e38893af4ca63cf8cb4839c318c252c0`
- `research/reviews/SG-05.md` — Git blob `d3c0cb9cb5dc385bf3b89c6cd49d4f16cdce17a3`
- `research/reviews/SG-03.md` — Git blob `5c43b2d0724fc3d8af8076bf0f4428c2d680253e`
- `research/reviews/SG-02.md` — Git blob `8957ca17c5f3835821593ea70e666e247cac6041`
- `research/reviews/SG-04.md` — Git blob `1a465c714e5693d8a1c9938ec20df458dad078e6`
- `research/reviews/SG-07.md` — Git blob `7810d724679e66e3f4ce749170e0e239261f0a40`
- `research/reviews/SG-06.md` — Git blob `4ad6130853f6d3aa8acdda4b4b130b9c761b26d5`
- `research/reviews/SG-01.md` — Git blob `3c985f4cb57ad0d614dba8d2d59631fa2f417e35`
- `research/reviews/SG-10.md` — Git blob `75a0955241491b1af433712100d7d47e9c2d7582`
- `research/reviews/SG-09.md` — Git blob `bde5c6beba2c3ac21abf948a8c44dfc7ba8c57c9`
- `research/reviews/SG-08.md` — Git blob `0c60ad67670f468ca2dba27fd550d1c2653610e2`
- `research/reviews/SG-12.md` — Git blob `46cacfbd85b42ebb33c8efc16728b34ea4d3a904`
- `research/reviews/SG-11.md` — Git blob `0897eeeb87eb10bc2d9e4574a6b2817abea3fcec`
- `research/reviews/SG-13.md` — Git blob `d0342ecc75bfae63f5ca67c355f432fc91c73a90`
- `research/reviews/SG-15.md` — Git blob `8f32371618193bcdefbc13fdc9958e7e98bc5629`
- `research/reviews/SG-14.md` — Git blob `2ad8cc8c01d6a5df2227a6f443b2a683b63f9f8a`
- `LeanProofs/SG08_Flareout.lean` — Git blob `5ad22b4db82113c0b57a61a7b23cf1d588dc0596`
- `experiments/test_spectral.py` — Git blob `28ace5c33acf55b53a9af4d0266bc5eaf66a04f7`
- `experiments/test_lensing.py` — Git blob `3132f3f60c51d56d1b9526709cf4f7aea42505cb`
- `lean-toolchain` — Git blob `7aca1d8a939cc24c413eddd793671cdce7070b74`
- `scripts/check-lean.sh` — Git blob `ce9286a5efca434cfdd3f8f04397e3e9c468bae7`
