# Two questions attached to Erdős Problem 169 follow from Erdős Problem 3 (Lean 4)

Let $f(k)$ be the supremum of $\sum_{n \in A} \frac{1}{n}$ over all sets $A$ of positive integers
with no $k$-term arithmetic progression. This is the quantity of
[erdosproblems.com/169](https://www.erdosproblems.com/169). That page records two statements next
to its main question:

- Gerver's theorem [Ge77] that [Problem 3](https://www.erdosproblems.com/3) is equivalent to
  $f(k)$ being finite for every $k$.
- A question of Erdős [Er80, p. 92]: for every $k \ge 3$ and $\varepsilon > 0$, does every set $A$
  with no $k$-term arithmetic progression have $\sum_{n \in A} \frac{1}{n} < \varepsilon$ as soon
  as $\min A$ is large enough in terms of $k$ and $\varepsilon$?

Problem 3 says that a set of positive integers whose reciprocals have a divergent sum contains
arbitrarily long arithmetic progressions. It was proved in September 2026 [OAI26].

This repository contains a Lean 4 / Mathlib proof that **the statement of Problem 3 implies both
statements**: the answer to the question of [Er80] is yes, and $f(k)$ is finite for every
$k \ge 3$.

```lean
theorem erdos_169.variants.uniform_tail_of_erdos_3
    (h3 : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ A : Set ℕ, 0 ∉ A → A.IsAPOfLengthFree k →
        (∀ n ∈ A, N ≤ n) → reciprocalSum A < ENNReal.ofReal ε

theorem erdos_169.variants.finite_extremal_sums_of_erdos_3
    (h3 : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → f k < ⊤
```

Here `reciprocalSum A = ∑' n : A, (n : ℝ≥0∞)⁻¹` and
`f k = ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : A.IsAPOfLengthFree k), reciprocalSum A`.

Both theorems are registered with Palomar as
[PALOMAR-2026-12-14-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000016&version=1)
(version 1, registered on 14 December 2026, from commit `fb76218`).

## What is and is not claimed

- Both theorems are **conditional**: they take the statement of Problem 3 as the hypothesis `h3`.
  The hypothesis is, word for word, the statement `Erdos3.erdos_3` of
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean).
  That file links a Lean proof of it [OAI26]. This repository does not import or check that proof.
- The argument is short, elementary and not new. Finiteness of $f(k)$ under Problem 3 is one
  direction of Gerver's theorem. We did not read [Ge77]. According to T. Tao's comments in the
  [discussion thread of Problem 169](https://www.erdosproblems.com/forum/thread/169)
  (4–5 September 2025), Gerver's proof puts the pieces in intervals that start at twice the end of
  the previous one and lets $k$ slip to $k + 1$. That is the block argument used below.
- The only point that may be new is the remark that the same argument answers the question of
  [Er80], now that Problem 3 is proved. We found no record of that: erdosproblems.com/169 was last
  edited on 4 April 2026, before Problem 3 was proved, and lists it as a question, and the thread
  does not mention it. The uniform-tail statement, the finiteness of every $f(k)$ and Problem 3
  are in fact equivalent; only the two implications above are formalized.
- The main question of Problem 169, whether $f(k) / \log W(k) \to \infty$, is not addressed.
- The definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength` and `Set.IsAPOfLengthFree` are copied
  from formal-conjectures (`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).
  `reciprocalSum`, `f` and the two conclusions are those of the statements
  `erdos_169.variants.uniform_tail` and `erdos_169.variants.finite_extremal_sums` proposed in
  [formal-conjectures pull request #6685](https://github.com/google-deepmind/formal-conjectures/pull/6685)
  (commit `934e31c`), which was open when this was written.

## Proof

Fix $k \ge 3$ and $\varepsilon > 0$, and suppose that for every $N$ there is a set
$A_N \subseteq [N, \infty)$ with no $k$-term progression and with reciprocal sum at least
$\varepsilon$.

1. A finite part $F_N \subseteq A_N$ has reciprocal sum at least $\varepsilon / 2$
   (`exists_finset_lt_sum`).
2. Define thresholds $N_0 = 1$ and $N_{i+1} = 2 \max F_{N_i} + N_i + 1$, and blocks
   $B_i = F_{N_i}$. If $p < q$, $x \in B_p$ and $y \in B_q$, then $2x < y$
   (`two_mul_lt_of_mem_blocks`). So the blocks are disjoint and the reciprocal sum of
   $B = \bigcup_i B_i$ diverges (`tsum_iUnion_blocks_eq_top`, `not_summable_of_tsum_eq_top`).
3. By Problem 3, $B$ contains a progression $a, a + d, \dots, a + kd$ with $d > 0$. Two consecutive
   terms $x < x + d$ other than the first pair satisfy $d \le x$, so $x + d \le 2x$, and by step 2
   they lie in the same block. Hence $a + d, \dots, a + kd$ lie in one block (`ap_subset_block`).
4. That is a $k$-term progression inside $F_{N_i} \subseteq A_{N_i}$, a contradiction
   (`uniform_tail`).

For the second theorem take $\varepsilon = 1$ and the corresponding $N$. A set $A$ of positive
integers with no $k$-term progression splits into its part below $N$, with reciprocal sum at most
$\sum_{1 \le n < N} \frac{1}{n}$, and its part from $N$ on, with reciprocal sum less than $1$
(`finite_extremal_sums`).

## Layout

| file | content |
| --- | --- |
| `Challenge.lean` | the definitions and the two statements with `sorry`; imports only Mathlib |
| `Solution.lean` | the same definitions and statements, proved from `Erdos169Tail` |
| `Erdos169Tail/Main.lean` | the proof (namespace `Erdos169Proof`) |
| `comparator.json` | comparator configuration |
| `formalization.yaml` | metadata |
| `check/` | axiom check and its output |

## Checking

```sh
lake exe cache get
lake build
lake env lean check/Axioms.lean   # [propext, Classical.choice, Quot.sound]
```

Lean `v4.35.0`, Mathlib `v4.35.0`. No `sorry` outside `Challenge.lean`, no `native_decide`.

## References

- [Er80] P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6
  (1980), 89–115. Cited from erdosproblems.com/169.
- [Ge77] J. L. Gerver, *The sum of the reciprocals of a set of integers with no arithmetic
  progression of k terms*, Proc. Amer. Math. Soc. 62 (1977), 211–214. Cited from
  erdosproblems.com/169.
- [OAI26] OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions*, OpenAI Math Release
  preprint (2026). Cited from formal-conjectures, `FormalConjectures/ErdosProblems/3.lean`.

## Use of AI

The proof and this text were written by Claude Fable 5.2 in Claude Code, operated by the GitHub
user ukniusanqian-alt. The proof is checked by Lean. No human has reviewed the proof text.

## License

Apache-2.0. The three definitions of arithmetic progressions are copied from
google-deepmind/formal-conjectures (Apache-2.0).
