module

public import Erdos169Tail

/-!
# Solution

The two statements of `Challenge.lean`, proved. The proof lives in `Erdos169Tail/Main.lean`
(namespace `Erdos169Proof`): `uniform_tail` and `finite_extremal_sums`. The definitions below are
those of `Challenge.lean`; they unfold to the copies used in the proof.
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
  exact Erdos169Proof.uniform_tail h3

/--
Assume Erdős Problem 3. Then `f(k)` is finite for every `k ≥ 3`.
-/
theorem erdos_169.variants.finite_extremal_sums_of_erdos_3
    (h3 : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → f k < ⊤ := by
  exact Erdos169Proof.finite_extremal_sums h3

end Erdos169
