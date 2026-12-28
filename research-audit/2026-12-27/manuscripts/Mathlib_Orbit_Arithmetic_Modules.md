# Nine modular lemmas for orbit dynamics, order and affine arithmetic

Ilakkuvaselvi Manoharan · Independent Researcher · ORCID 0009-0008-8073-5416 · 2026-12-27 · archival companion v1

## Abstract
This companion retrospectively documents exact existing owner-fork research milestones as independently addressable modules. The mathematical explanations are AI-assisted reconstructions from the existing source/PR records, not claims of novel independent theorems. Original contributor attribution and reviews remain attached to their respective PRs. No fresh build is claimed for these historical ports. Independent review is pending.

## ML-02 — Well-founded orbit entry

**Question and objective.** Isolate the exact reusable result of [fork PR #2](https://github.com/ilakkmanoharan/mathlib4/pull/2).

**Statement.** Given a self-map f, predicate P, and a well-founded relation ≺, assume for every x there exists k with P(f^k(x)) or f^k(x)≺x. Then every x reaches P in finite time.

**Proof and reduction.** Well-founded induction at x: take such k. In the first branch stop. Otherwise apply the induction hypothesis to y=f^k(x), obtaining j with P(f^j(y)); the iterate addition law gives P(f^(k+j)(x)). The conclusion is conditional, not universal Collatz descent.

**Formal evidence and prior work.** Current historical source at head fe2f3b5619629a2e2bc0b6b066fcd4fe1b905804:
- [Mathlib/Logic/Function/Iterate.lean](https://github.com/ilakkmanoharan/mathlib4/blob/fe2f3b5619629a2e2bc0b6b066fcd4fe1b905804/Mathlib/Logic/Function/Iterate.lean) (blob d951fd954e35d33491d5e1823aaeb38863fc3882)
- https://github.com/leanprover-community/mathlib4/pull/47363
- https://sci-layer.vercel.app/articles/arithmetic-geometry-collatz-dynamics
- https://github.com/leanprover-community/mathlib4/actions/runs/49405876300

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-03 — Injectivity at nonperiodic orbit points

**Question and objective.** Isolate the exact reusable result of [fork PR #3](https://github.com/ilakkmanoharan/mathlib4/pull/3).

**Statement.** For any f and x, the map n↦f^n(x) is injective when restricted to n whose image is not periodic.

**Proof and reduction.** If m<n have the same image, applying the iterate addition identity to f^m(x) shows that n−m is a positive period, contradicting nonperiodicity. The symmetric case follows by swapping times.

**Formal evidence and prior work.** Current historical source at head aad4c7d6781bab8cc2bb3621fef3ffa6d39f1b90:
- [Mathlib/Dynamics/PeriodicPts/Defs.lean](https://github.com/ilakkmanoharan/mathlib4/blob/aad4c7d6781bab8cc2bb3621fef3ffa6d39f1b90/Mathlib/Dynamics/PeriodicPts/Defs.lean) (blob f34b4324e435655fb00edcc743523e957535ba7e)
- https://github.com/leanprover-community/mathlib4/pull/47393
- https://sci-layer.vercel.app/articles/syracuse-inverse-word-source-injection
- https://github.com/leanprover-community/mathlib4/actions/runs/49522359881

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-04 — Directed intersections and least elements

**Question and objective.** Isolate the exact reusable result of [fork PR #4](https://github.com/ilakkmanoharan/mathlib4/pull/4).

**Statement.** Let S_i be a downward-directed family of sets in a partial order, each with chosen least element m_i. The element m_j is least in the intersection iff all m_i≤m_j. The greatest-element result follows by order duality.

**Proof and reduction.** Necessity follows from membership in all S_i. For sufficiency choose S_k⊆S_i∩S_j. Its least point m_k belongs to S_j, so m_j≤m_k; the hypothesis implies m_k≤m_j. Thus m_j=m_k belongs to S_i. Any common point is in S_j and is at least m_j.

**Formal evidence and prior work.** Current historical source at head e919bfb4f0d17d50125e7c7b7d8c8ab404ff2f0d:
- [Mathlib/Order/Bounds/Basic.lean](https://github.com/ilakkmanoharan/mathlib4/blob/e919bfb4f0d17d50125e7c7b7d8c8ab404ff2f0d/Mathlib/Order/Bounds/Basic.lean) (blob 2f57294773b9baa9ff4c668d46f012277111cbb0)
- https://github.com/leanprover-community/mathlib4/pull/47378
- https://sci-layer.vercel.app/articles/adic-geometry-collatz-survivor-trees
- https://github.com/leanprover-community/mathlib4/actions/runs/49446249380

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-05 — First hitting time under delayed start

**Question and objective.** Isolate the exact reusable result of [fork PR #5](https://github.com/ilakkmanoharan/mathlib4/pull/5).

**Statement.** On the discrete natural time specialization with ∞ for no hit, for t0≤t1, the first hit H(t0) equals H(t1) iff t1≤H(t0). The source states the more general conditionally complete lattice result.

**Proof and reduction.** The hit set after t1 is a subset of that after t0. When t1≤H(t0), a finite earliest hit remains eligible, or both hit sets are empty. Conversely H(t1)≥t1, so equality implies the bound.

**Formal evidence and prior work.** Current historical source at head f588388f1d03eb371cd68cc64d937679c8a8818a:
- [Mathlib/Dynamics/HittingTime.lean](https://github.com/ilakkmanoharan/mathlib4/blob/f588388f1d03eb371cd68cc64d937679c8a8818a/Mathlib/Dynamics/HittingTime.lean) (blob 905ffc1f5b2f499a89b11534478e4ef2142d34fa)
- https://github.com/leanprover-community/mathlib4/pull/47371
- https://sci-layer.vercel.app/articles/collatz-orbit-growth-and-cycle-certificates
- https://github.com/leanprover-community/mathlib4/actions/runs/49415843142

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-06 — Variable step-length clocks

**Question and objective.** Isolate the exact reusable result of [fork PR #6](https://github.com/ilakkmanoharan/mathlib4/pull/6).

**Statement.** If g(x)=f^{r(x)}(x) for a natural-valued r, then g^n(x)=f^{Σ_{i<n}r(g^i(x))}(x).

**Proof and reduction.** Induct on n. At n=0 the sum is zero. Apply g to the current point using the defining identity and add the new step length to the accumulated sum. This compares clocks without asserting that either orbit terminates.

**Formal evidence and prior work.** Current historical source at head 9d84104eaaaf287f171512852799acd668552067:
- [Mathlib/Dynamics/BirkhoffSum/Basic.lean](https://github.com/ilakkmanoharan/mathlib4/blob/9d84104eaaaf287f171512852799acd668552067/Mathlib/Dynamics/BirkhoffSum/Basic.lean) (blob c5bb29773aa5fee67dbde58bb4f7db08bc5cda60)
- https://github.com/leanprover-community/mathlib4/pull/47370
- https://sci-layer.vercel.app/articles/analytic-collatz-reductions
- https://github.com/leanprover-community/mathlib4/actions/runs/49415837420

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-07 — Geometric sum endpoint bound

**Question and objective.** Isolate the exact reusable result of [fork PR #7](https://github.com/ilakkmanoharan/mathlib4/pull/7).

**Statement.** For x≥0 in an ordered commutative ring, 2Σ_{i=0}^n x^i≤(n+1)(1+x^n).

**Proof and reduction.** For i≤n the factors x^i−1 and x^(n−i)−1 have the same weak sign (split x≤1 and 1≤x). Expanding their nonnegative product yields x^i+x^(n−i)≤1+x^n. Sum the paired inequalities and use reversal of the finite index set.

**Formal evidence and prior work.** Current historical source at head 6b8840731b8a7dca26b368b49e193dbcc4060616:
- [Mathlib/Algebra/Order/Ring/GeomSum.lean](https://github.com/ilakkmanoharan/mathlib4/blob/6b8840731b8a7dca26b368b49e193dbcc4060616/Mathlib/Algebra/Order/Ring/GeomSum.lean) (blob d0676bbf08918b72c73108a7642e46b4e53ccc2e)
- https://github.com/leanprover-community/mathlib4/pull/47381
- https://sci-layer.vercel.app/articles/collatz-finite-wave-damping
- https://github.com/leanprover-community/mathlib4/actions/runs/49446288003

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-08 — Division-free affine recurrence

**Question and objective.** Isolate the exact reusable result of [fork PR #8](https://github.com/ilakkmanoharan/mathlib4/pull/8).

**Statement.** In a commutative ring, if d u(j+1)=a u(j)+c for 0≤j<n then d^n u(n)=a^n u(0)+c Σ_{i<n} a^(n−1−i)d^i.

**Proof and reduction.** Induction: multiply the recurrence by d^n, substitute the induction equality for d^n u(n), and distribute. Multiplying the existing sum by a and appending d^n gives the next mixed geometric sum. No division, so d=0 remains permitted.

**Formal evidence and prior work.** Current historical source at head a8cafc69b1ff294dc83b140695ab9c38fea02f7b:
- [Mathlib/Algebra/Ring/GeomSum.lean](https://github.com/ilakkmanoharan/mathlib4/blob/a8cafc69b1ff294dc83b140695ab9c38fea02f7b/Mathlib/Algebra/Ring/GeomSum.lean) (blob 3195d2709a540914844a1f3740fc60596526f923)
- https://github.com/leanprover-community/mathlib4/pull/47365
- https://sci-layer.vercel.app/articles/collatz-repeat-parity
- https://github.com/leanprover-community/mathlib4/actions/runs/49412827250

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-09 — Periodic entry from recurrent finite visits

**Question and objective.** Isolate the exact reusable result of [fork PR #9](https://github.com/ilakkmanoharan/mathlib4/pull/9).

**Statement.** If a deterministic orbit visits a finite set S infinitely many times, it has a periodic point in S.

**Proof and reduction.** An infinite set of visit indices maps into S, so two distinct indices have the same state by finite pigeonhole. Their positive time difference is a period. No claim is made about which cycle occurs.

**Formal evidence and prior work.** Current historical source at head 1217dc92e9e7b71012a9a07e1a9c10102fa5dcd5:
- [Mathlib/Dynamics/PeriodicPts/Lemmas.lean](https://github.com/ilakkmanoharan/mathlib4/blob/1217dc92e9e7b71012a9a07e1a9c10102fa5dcd5/Mathlib/Dynamics/PeriodicPts/Lemmas.lean) (blob 9514e26801150ab0aab9af390b4bc65097bdc973)
- https://github.com/leanprover-community/mathlib4/pull/47366
- https://sci-layer.vercel.app/articles/collatz-orbit-growth-and-cycle-certificates
- https://github.com/leanprover-community/mathlib4/actions/runs/49412836520

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## ML-10 — Initial congruence and orbit residues

**Question and objective.** Isolate the exact reusable result of [fork PR #10](https://github.com/ilakkmanoharan/mathlib4/pull/10).

**Statement.** Let m≠0 be an integer modulus. For any two points congruent mod m, assume m(f(y)−f(x))=a(y−x) for some integer a coprime to m. Agreement of the first n orbit residues mod m is equivalent to initial agreement mod m^n.

**Proof and reduction.** For n=0 both conditions are trivial. If x≡y mod m, write y−x=mq. The identity and m≠0 give f(y)−f(x)=aq. Coprimality implies m^k divides aq iff m^k divides q. Hence agreement mod m^(k+1) is equivalent to initial agreement mod m plus next-state agreement mod m^k. Apply induction. The theorem is a finite coding statement, not a global orbit termination proof.

**Formal evidence and prior work.** Current historical source at head 2714a908b34805f0b3e9acee325564d5e12fafc4:
- [Mathlib/Dynamics/ResidueWord.lean](https://github.com/ilakkmanoharan/mathlib4/blob/2714a908b34805f0b3e9acee325564d5e12fafc4/Mathlib/Dynamics/ResidueWord.lean) (blob a52fa1283c73ebb504c614e1b9f6b51c09595783)
- https://github.com/leanprover-community/mathlib4/pull/47372
- https://github.com/leanprover-community/mathlib4/actions/runs/49415853479

**Open obligation.** Verify the precise source hypotheses and reproduce the pinned historical toolchain before presenting a fresh checker receipt. Any broader conjecture or claimed application needs its own proof. Keep prior contributor attribution and upstream status distinct.

## Reproducibility and limitations
Check out the exact linked commits, use the repository's pinned Lean toolchain and dependency revision, build the changed module, then run `#print axioms` on every relevant declaration. Compare with historical CI and preserve any failures. No new DOI, upstream acceptance, or solution to an open problem is asserted. This is an archival companion to existing research and should not be deposited independently as duplicate work.
