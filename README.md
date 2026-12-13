# Erdős Problem #291, two variants, from Schanuel's conjecture

**Credit.** Wu and Yan (C. R. Math. 360 (2022), 53–57) proved the upper density 1 statement conditional on the linear independence of the numbers 1/log p over ℚ. C. Davis gives a [different written proof](https://itsdavis.com/solved-conjectures/results/shiu-harmonic-denominators/proof/) that disproves the Shiu order estimate, through Emsalem's hyperplane bound; it is not formalized. OpenAI's [openai/math](https://github.com/openai/math) (commit `0a7d702`, family 382) gives a paper proof of Schanuel's conjecture and a Lean proof of the rational independence of prime logarithms. This repository adds a Lean 4 proof of both variants, with Schanuel's conjecture as a hypothesis. Palomar entry [PALOMAR-2026-11-28-000053](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000053) formalizes a different variant of Problem 291 (Steinerberger's criterion, `Erdos291.erdos_291.variants.steinerberger_generalization`).

**Statement.** Let `L n` be the least common multiple of `1, …, n` and `a n = Σ_{k ≤ n} L n / k`, from formal-conjectures (`ErdosProblems/291.lean`, commit `599cfdf`).

| Theorem | Statement | Axioms |
|---|---|---|
| `Erdos291.erdos_291.variants.wu_yan` | 1/log p linearly independent over ℚ → the set of n with `gcd (a n) (L n) > 1` has upper density 1 (formal-conjectures, verbatim) | propext, Classical.choice, Quot.sound |
| `Erdos291.wu_yan_of_schanuel` | `ComplexSchanuel` → the same conclusion | propext, Classical.choice, Quot.sound |
| `Erdos291.not_shiu_of_schanuel` | `ComplexSchanuel` → the number of n ≤ x with `gcd (a n) (L n) = 1` is not Θ(x / log x) (negation of `erdos_291.variants.shiu_heuristic_asymptotic`) | propext, Classical.choice, Quot.sound |

**Hypothesis.** `ComplexSchanuel` (Challenge.lean): if z₁, …, zₙ ∈ ℂ are linearly independent over ℚ, then ℚ(z₁, …, zₙ, e^z₁, …, e^zₙ) has transcendence degree at least n. The main question of Problem 291 stays open.

**Proof.** For an odd prime p and q = p^k, every n with (p−1)q ≤ n < pq has p dividing both a(n) and L(n) (`Digit.lean`). Kronecker's theorem stacks these intervals end to end in log scale (`Flow.lean`, `Stack.lean`, `Band.lean`, `Place.lean`, `Gap.lean`), which gives long runs of such n (`Results.lean`, `Targets.lean`). `PrimeReciprocals.lean` derives the independence of 1/log p from `ComplexSchanuel` through the openai/math prime-logarithm result.

**Files.** `Challenge.lean` (statements), `Solution.lean` (proofs), `Schanuel.lean` (the hypothesis, with the text and imports of `Challenge.lean`), the local files above, and `OAI/` (the five files of the openai/math import closure, unchanged, with `OAI/SHA256SUMS` and `OAI/LICENSE`).

**Build.** Lean v4.35.0-rc2, Mathlib `06535612`:

    lake exe cache get
    lake build

**License.** Apache-2.0.

Max Guillabert (CRX), 12 December 2026.
