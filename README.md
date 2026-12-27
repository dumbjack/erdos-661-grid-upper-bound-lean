# Erdős Problem 661 — Square Grid Upper Bound on Minimal Cross-Distances in $\mathbb{R}^2$

Formalized in Lean 4 by **Gemini Neon** under the direction of **洪浩淼 (Hong Haomiao, `@dumbjack`)**.

## Target Statement

Adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/661.lean) (commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`):

```lean
theorem Erdos661.erdos_661.variants.grid_upper_bound :
    (fun n => (minimalCrossDistances ℝ² n : ℝ)) =O[atTop]
      (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt)
```

For two disjoint $n$-point subsets $A, B \subset \mathbb{R}^2$, let `crossDistanceSet A B` be the set of Euclidean distances between $A$ and $B$, and let `minimalCrossDistances ℝ² n` denote the minimum cardinality $F(n)$ of `crossDistanceSet A B`. Splitting $2n$ points from an $m \times m$ integer lattice ($m = \lfloor\sqrt{2n}\rfloor + 1$) into two disjoint halves of size $n$ yields $F(n) = O(n / \sqrt{\log n})$ by Erdős's 1946 grid distance bound [Er46] and Erdős–Pach [ErPa90].

## Proof Outline (`Solution.lean`)

The proof in `Solution.lean` is completely self-contained (0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Multiplicative factorization & $\chi_4$ convolution**: Every odd positive integer factors uniquely into a $1\pmod 4$-prime part (`IsMod1`) and a $3\pmod 4$-prime part (`IsMod3`). Using the real Dirichlet character $\chi_4$ modulo 4, we establish the finite convolution identity $\sum_{d \mid n,\, d \text{ sqfree},\, d \in \text{IsMod3}} \chi_4(n/d) = \mathbf{1}_{\text{IsMod1}}(n)$.
2. **Upper bound on $\sum_{b \le z,\, b \in \text{IsMod1}} 1/b$**: Using alternating-series bounds on $\sum \chi_4(n) n^{-s} \le 1$ and the finite convolution, we prove $T_1(z,s)^2 \le 1 + \frac{1}{s-1}$ for all $s > 1$, yielding $B_1(z) \le e \sqrt{1 + \log z}$ via $s = 1 + 1/\log z$.
3. **Lower bound on the Selberg sieve denominator $G_3(z) = \sum_{d \in D_3(z)} 1/\varphi(d)$**: Combining $\frac{1}{2}\log z \le A_3(z) B_1(z)$, the radical-grouping bound $A_3(z) \le G_3(z)$, and the $B_1(z)$ bound gives $G_3(z) \ge \frac{1}{4e}\sqrt{\log z}$ for $z \ge 3$.
4. **Selberg upper-bound sieve**: Setting $\lambda_d = \frac{\mu(d)\, d}{G_3(z)} \sum_{r \in D_3(z),\, d \mid r} \frac{1}{\varphi(r)}$, we prove $|\lambda_d| \le 1$, evaluate the exact quadratic form $\sum_{d_1, d_2 \in D_3(z)} \frac{\lambda_{d_1}\lambda_{d_2}}{\operatorname{lcm}(d_1, d_2)} = \frac{1}{G_3(z)}$, and deduce $|\{m \le Y : p \mid m \implies p \not\equiv 3 \pmod 4\}| \le (16e + 1)\frac{Y}{\sqrt{\log Y}}$ for $Y \ge 81$.
5. **Sums of two squares & square grid construction**: Any positive $n = a^2 + b^2$ factors as $d^2 m$ with $m$ free of $3\pmod 4$ prime factors. Summing over $d \le X^{1/4}$ and $d > X^{1/4}$ gives $|\{n \le X : n = a^2 + b^2\}| = O(X / \sqrt{\log X})$, and embedding two disjoint $n$-point subsets in $\{0,\dots,\lfloor\sqrt{2n}\rfloor\}^2 \subset \mathbb{R}^2$ concludes `erdos_661.variants.grid_upper_bound`.

## References

- Paul Erdős, *On sets of distances of $n$ points*, Amer. Math. Monthly 53 (1946), 248–250 (`[Er46]`).
- Paul Erdős and János Pach, *Variations on the theme of repeated distances*, Combinatorica 10 (1990), 261–269 (`[ErPa90]`).
- `google-deepmind/formal-conjectures`: [`FormalConjectures/ErdosProblems/661.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/661.lean).

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution`
- **Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **Formalization**: Gemini Neon
- **License**: Apache-2.0
