# Erdős Problem #291, two variants

**Credit.** Wu and Yan (C. R. Math. 360 (2022), 53–57) proved the upper density 1 statement conditional on the linear independence of the numbers 1/log p over ℚ. OpenAI's [openai/math](https://github.com/openai/math) (commit `0a7d702`, family 382) contains a Lean 4 proof of Schanuel's conjecture over ℂ, `OAI.NumberTheory.Transcendence.schanuel`. This repository builds that proof and uses it to remove the independence hypothesis. C. Davis gives a [different written proof](https://itsdavis.com/solved-conjectures/results/shiu-harmonic-denominators/proof/) that disproves the Shiu order estimate, through Emsalem's hyperplane bound; it is not formalized, and this repository makes no priority claim over it. Palomar entry [PALOMAR-2026-11-28-000053](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000053) formalizes a different variant of Problem 291 (Steinerberger's criterion).

**Statement.** Let `L n` be the least common multiple of `1, …, n` and `a n = Σ_{k ≤ n} L n / k`. formal-conjectures (`ErdosProblems/291.lean`, commit `f606af1`) supplies `L`, `a`, `erdos_291.variants.wu_yan` and `erdos_291.variants.shiu_heuristic_asymptotic`. Here `wu_yan` is proved without its hypothesis `h_indep`, and `not_shiu_heuristic_asymptotic` is the negation of `shiu_heuristic_asymptotic`. Part (i) of Problem 291, whether `gcd (a n) (L n) = 1` for infinitely many n (`erdos_291.parts.i`), is *open*.

| Theorem | Statement | Axioms |
|---|---|---|
| `Erdos291.erdos_291.variants.wu_yan` | the set of n with `gcd (a n) (L n) > 1` has upper density 1 (formal-conjectures statement without `h_indep`) | propext, Classical.choice, Quot.sound |
| `Erdos291.erdos_291.variants.not_shiu_heuristic_asymptotic` | the number of n ≤ x with `gcd (a n) (L n) = 1` is not Θ(x / log x) (negation of formal-conjectures `shiu_heuristic_asymptotic`) | propext, Classical.choice, Quot.sound |

**Proof.** For an odd prime p and q = p^k, every n with (p−1)q ≤ n < pq has p dividing both a(n) and L(n) (`Digit.lean`). Kronecker's theorem stacks these intervals end to end in log scale (`Flow.lean`, `Stack.lean`, `Band.lean`, `Place.lean`, `Gap.lean`), which gives long runs of such n (`Results.lean`, `Targets.lean`). `PrimeReciprocals.lean` derives the independence of 1/log p from `ComplexSchanuel` (`Schanuel.lean`, stated in Mathlib terms). `Logs.lean` supplies `ComplexSchanuel` from `OAI.NumberTheory.Transcendence.schanuel`; Lean checks that the openai/math theorem has this type.

**Files.** `Challenge.lean` (statements), `Solution.lean` (proofs), the local files above, and `OAI/`: the import closure of `OAI.NumberTheory.Transcendence.Schanuel` in openai/math `0a7d702` (5,984 files), with `OAI/SHA256SUMS` and `OAI/LICENSE`. `OAI/PATCHES.patch` lists the edits in 26 of these files, made to build on Lean v4.35.0-rc2 and the Mathlib below. The edits add no `sorry`, `axiom` or `admit`, and they leave the statement of `schanuel` unchanged.

**Version.** Version 1 (commit `daaae07`) kept Schanuel's conjecture as a hypothesis.

**Build.** Lean v4.35.0-rc2, Mathlib `06535612`:

    lake exe cache get
    lake build

**License.** Apache-2.0. The files under `OAI/` keep the openai/math license (`OAI/LICENSE`).

Max Guillabert (CRX), 13 December 2026.
