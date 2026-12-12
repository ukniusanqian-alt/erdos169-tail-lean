module

public import Mathlib

/-!
# Challenge: two questions attached to Erdős Problem 169 follow from Erdős Problem 3

Let `f(k)` be the supremum of `∑_{n ∈ A} 1/n` over all sets `A` of positive integers with no
`k`-term arithmetic progression (https://www.erdosproblems.com/169).

* Erdős Problem 3 (https://www.erdosproblems.com/3) states that a set of positive integers whose
  reciprocals have a divergent sum contains arbitrarily long arithmetic progressions.
* Erdős asked (*A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980),
  89–115, p. 92) whether, for every `k ≥ 3` and `ε > 0`, every set `A` with no `k`-term arithmetic
  progression has `∑_{n ∈ A} 1/n < ε` as soon as `min A` is large enough in terms of `k` and `ε`.

Both statements below take the statement of Problem 3 as a hypothesis. The first is the
uniform-tail question of [Er80]. The second is the finiteness of `f(k)` for every `k ≥ 3`.

The definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength` and `Set.IsAPOfLengthFree` are those of
google-deepmind/formal-conjectures (`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`), and
the hypothesis is the statement of `Erdos3.erdos_3` there. This file imports only Mathlib.
-/

@[expose] public section

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$ when $l$ is finite, and $S = \{a, a + d, a + 2d, ...\}$
when $l = \top$.
-/
def Set.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
-/
def Set.IsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- We say that a set `s` is free of arithmetic progressions of length `l` if `s` contains no
non-trivial arithmetic progressions of length `l`. -/
def Set.IsAPOfLengthFree {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

namespace Erdos169

open scoped ENNReal

/-- The reciprocal sum of a set of positive integers, allowing an infinite value. -/
noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

/--
The supremum of the reciprocal sums over all sets of positive integers containing
no nontrivial arithmetic progression of length `k`.
-/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : A.IsAPOfLengthFree k), reciprocalSum A

/--
Assume Erdős Problem 3. Then for every `k ≥ 3` and `ε > 0` there is `N` such that every set of
integers `≥ N` with no `k`-term arithmetic progression has reciprocal sum less than `ε`.
-/
theorem erdos_169.variants.uniform_tail_of_erdos_3
    (h3 : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ A : Set ℕ, 0 ∉ A → A.IsAPOfLengthFree k →
        (∀ n ∈ A, N ≤ n) → reciprocalSum A < ENNReal.ofReal ε := by
  sorry

/--
Assume Erdős Problem 3. Then `f(k)` is finite for every `k ≥ 3`.
-/
theorem erdos_169.variants.finite_extremal_sums_of_erdos_3
    (h3 : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → f k < ⊤ := by
  sorry

end Erdos169
