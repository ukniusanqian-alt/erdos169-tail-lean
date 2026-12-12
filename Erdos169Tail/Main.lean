/-
Copyright (c) 2026 ukniusanqian-alt. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ukniusanqian-alt
-/
module

public import Mathlib

/-!
# Two questions attached to Erdős Problem 169 follow from Erdős Problem 3

Let `f(k)` be the supremum of `∑_{n ∈ A} 1/n` over all sets `A` of positive integers with no
`k`-term arithmetic progression (https://www.erdosproblems.com/169). Erdős Problem 3
(https://www.erdosproblems.com/3) states that a set of positive integers whose reciprocals have a
divergent sum contains arbitrarily long arithmetic progressions.

Taking the statement of Problem 3 as a hypothesis `h3`, this file proves:

* `uniform_tail`: for every `k ≥ 3` and `ε > 0` there is `N` such that every set of integers `≥ N`
  with no `k`-term arithmetic progression has reciprocal sum `< ε`;
* `finite_extremal_sums`: `f(k) < ∞` for every `k ≥ 3`.

## Proof of `uniform_tail`

Suppose not. Then for every `N` there is a finite set `F N` of integers `≥ N` with no `k`-term
progression and `∑_{n ∈ F N} 1/n ≥ ε/2` (a finite part of a counterexample). Define thresholds
`thr 0 = 1`, `thr (i + 1) = 2 * max (F (thr i)) + thr i + 1` and blocks `F (thr i)`. If `p < q`,
`x` is in block `p` and `y` in block `q`, then `2 * x < y` (`two_mul_lt_of_mem_blocks`). So the
blocks are pairwise disjoint and their union `B` has a divergent reciprocal sum. By `h3`, `B`
contains a progression `a, a + d, …, a + k * d` with `d > 0`. Two consecutive terms `x < x + d`
other than the first satisfy `d ≤ x`, hence `x + d ≤ 2 * x`, so they are in the same block
(`ap_subset_block`). Thus `a + d, …, a + k * d` is a `k`-term progression inside one block, which
is impossible.

The definitions `IsAPOfLengthWith`, `IsAPOfLength`, `IsAPOfLengthFree` are copies of those of
google-deepmind/formal-conjectures (`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).
-/

@[expose] public section

namespace Erdos169Proof

open scoped ENNReal

/-- A set `s` is an arithmetic progression of length `l` with first term `a` and difference `d`. -/
def IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- A set `s` is an arithmetic progression of length `l` (possibly infinite). -/
def IsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, IsAPOfLengthWith s l a d

/-- A set `s` contains no non-trivial arithmetic progression of length `l`. -/
def IsAPOfLengthFree {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLength t l → l ≤ 1

/-- The reciprocal sum of a set of positive integers, allowing an infinite value. -/
noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

/-- The supremum of the reciprocal sums over all sets of positive integers containing no
nontrivial arithmetic progression of length `k`. -/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : IsAPOfLengthFree A k), reciprocalSum A

/-! ### Arithmetic progressions of natural numbers -/

/-- The set `{a, a + d, …, a + (k - 1) * d}` of natural numbers with `d > 0` is an arithmetic
progression of length `k`. -/
theorem isAPOfLength_of_pos (a : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    IsAPOfLength {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} k := by
  refine ⟨a, d, ?_, rfl⟩
  have h : {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} =
      (fun n : ℕ ↦ a + n • d) '' (Finset.range k : Set ℕ) := by
    ext x
    simp
  have hinj : Set.InjOn (fun n : ℕ ↦ a + n • d) (Finset.range k : Set ℕ) := by
    intro n _ m _ hnm
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hnm)
  change Set.encard _ = _
  rw [h, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- An arithmetic progression of natural numbers of length at least `2` has positive difference. -/
theorem pos_of_isAPOfLengthWith {S : Set ℕ} {K a d : ℕ} (hK : 2 ≤ K)
    (h : IsAPOfLengthWith S K a d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    obtain ⟨hc, hS⟩ := h
    have hsub : S ⊆ {a} := by
      rw [hS]
      rintro x ⟨n, -, rfl⟩
      simp
    have h1 : S.encard ≤ 1 := (Set.encard_le_encard hsub).trans (Set.encard_singleton a).le
    have h2 : (K : ℕ∞) ≤ 1 := hc ▸ h1
    have h3 : K ≤ 1 := by exact_mod_cast h2
    omega
  · exact hd

/-! ### Thresholds and blocks -/

/-- The thresholds: `thr F 0 = 1` and `thr F (i + 1)` exceeds twice every element of the block
`F (thr F i)`. -/
def thr (F : ℕ → Finset ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * (F (thr F i)).sup id + thr F i + 1

/-- The thresholds are positive. -/
theorem thr_pos (F : ℕ → Finset ℕ) (i : ℕ) : 1 ≤ thr F i := by
  cases i <;> simp [thr]

/-- The thresholds are non-decreasing. -/
theorem thr_mono (F : ℕ → Finset ℕ) : Monotone (thr F) :=
  monotone_nat_of_le_succ fun i ↦ by
    simp only [thr]
    omega

/-- Separation of the blocks: if every element of `F N` is `≥ N`, then an element `y` of a later
block `F (thr F q)` is more than twice any element `x` of an earlier block `F (thr F p)`. -/
theorem two_mul_lt_of_mem_blocks {F : ℕ → Finset ℕ} (hF : ∀ N, ∀ n ∈ F N, N ≤ n) {p q x y : ℕ}
    (hpq : p < q) (hx : x ∈ F (thr F p)) (hy : y ∈ F (thr F q)) : 2 * x < y := by
  have h1 : x ≤ (F (thr F p)).sup id := Finset.le_sup (f := id) hx
  have h2 : thr F (p + 1) ≤ thr F q := thr_mono F hpq
  have h3 : thr F q ≤ y := hF _ _ hy
  simp only [thr] at h2
  omega

/-- The combinatorial heart. Let `Bk i` be sets of natural numbers such that elements of a later
set are more than twice the elements of an earlier one. If all terms `a + n * d`, `n ≤ k`, of a
progression with `d > 0` lie in the union of the `Bk i`, then the terms with `1 ≤ n ≤ k` lie in a
single `Bk i`. -/
theorem ap_subset_block {Bk : ℕ → Set ℕ}
    (hsep : ∀ p q x y, p < q → x ∈ Bk p → y ∈ Bk q → 2 * x < y)
    {a d : ℕ} (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ n, n ≤ k → ∃ i, a + n * d ∈ Bk i) :
    ∃ i, ∀ n, 1 ≤ n → n ≤ k → a + n * d ∈ Bk i := by
  obtain ⟨i, hi⟩ := h 1 hk
  refine ⟨i, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact fun _ ↦ hi
  | succ j hj ih =>
    intro hjk
    have hxj : a + j * d ∈ Bk i := ih (by omega)
    obtain ⟨q, hq⟩ := h (j + 1) hjk
    have hjd : d ≤ j * d := Nat.le_mul_of_pos_left d (by omega)
    have hsucc : (j + 1) * d = j * d + d := Nat.succ_mul j d
    rcases lt_trichotomy i q with hlt | rfl | hgt
    · have := hsep i q _ _ hlt hxj hq
      omega
    · exact hq
    · have := hsep q i _ _ hgt hq hxj
      omega

/-! ### Reciprocal sums -/

/-- If the blocks `Bk i` are pairwise disjoint finite sets, each with reciprocal sum at least
`δ ≠ 0`, then the reciprocal sum of their union is infinite. -/
theorem tsum_iUnion_blocks_eq_top {Bk : ℕ → Finset ℕ} {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (hdisj : Set.univ.PairwiseDisjoint fun i ↦ (Bk i : Set ℕ))
    (hsum : ∀ i, δ ≤ ∑ n ∈ Bk i, (n : ℝ≥0∞)⁻¹) :
    ∑' n : (⋃ i, (Bk i : Set ℕ)), ((n : ℕ) : ℝ≥0∞)⁻¹ = ⊤ := by
  rw [ENNReal.tsum_biUnion (f := fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹) hdisj, eq_top_iff,
    ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hδ]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  rw [Finset.tsum_subtype' (Bk i) fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹]
  exact hsum i

/-- If `0 ∉ B` and the reciprocal sum of `B` in `ℝ≥0∞` is infinite, then the real series
`∑_{a ∈ B} 1 / a` is not summable. -/
theorem not_summable_of_tsum_eq_top {B : Set ℕ} (h0 : 0 ∉ B)
    (h : ∑' n : B, ((n : ℕ) : ℝ≥0∞)⁻¹ = ⊤) : ¬ Summable fun a : B ↦ 1 / (a : ℝ) := by
  intro hs
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun n : B ↦ by positivity) hs
  have h2 : ∀ n : B, ENNReal.ofReal (1 / (n : ℝ)) = ((n : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    have hn : 0 < (n : ℕ) := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ n.2)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  simp only [h2] at h1
  rw [h] at h1
  exact ENNReal.ofReal_ne_top h1

/-- A reciprocal sum that exceeds `δ` has a finite partial sum that exceeds `δ`. -/
theorem exists_finset_lt_sum {A : Set ℕ} {δ : ℝ≥0∞} (h : δ < ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ F : Finset ℕ, (F : Set ℕ) ⊆ A ∧ δ < ∑ n ∈ F, (n : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at h
  obtain ⟨s, hs⟩ := h
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · rw [Finset.sum_map]
    exact hs

/-! ### The two theorems -/

/-- Assume Erdős Problem 3. Then for every `k ≥ 3` and `ε > 0` there is `N` such that every set of
integers `≥ N` with no `k`-term arithmetic progression has reciprocal sum less than `ε`. -/
theorem uniform_tail
    (h3 : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, IsAPOfLength S k) :
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ A : Set ℕ, 0 ∉ A → IsAPOfLengthFree A k →
        (∀ n ∈ A, N ≤ n) → reciprocalSum A < ENNReal.ofReal ε := by
  intro k hk ε hε
  by_contra hcon
  push Not at hcon
  -- A finite part of every counterexample still has reciprocal sum at least `δ = ε / 2`.
  have hε0 : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have hδ0 : ENNReal.ofReal ε / 2 ≠ 0 := by simpa using hε
  have hδlt : ENNReal.ofReal ε / 2 < ENNReal.ofReal ε :=
    ENNReal.half_lt_self hε0 ENNReal.ofReal_ne_top
  have key : ∀ N : ℕ, ∃ F : Finset ℕ, (∀ n ∈ F, N ≤ n) ∧ IsAPOfLengthFree (F : Set ℕ) k ∧
      ENNReal.ofReal ε / 2 ≤ ∑ n ∈ F, (n : ℝ≥0∞)⁻¹ := by
    intro N
    obtain ⟨A, -, hfree, hN, hsum⟩ := hcon N
    obtain ⟨F, hFA, hF⟩ := exists_finset_lt_sum (hδlt.trans_le hsum)
    exact ⟨F, fun n hn ↦ hN n (hFA hn), fun t ht ↦ hfree t (ht.trans hFA), hF.le⟩
  choose F hFge hFfree hFsum using key
  -- The blocks `F (thr F i)` and their union `B`.
  have hsep : ∀ p q x y, p < q → x ∈ (F (thr F p) : Set ℕ) → y ∈ (F (thr F q) : Set ℕ) →
      2 * x < y := fun p q x y hpq hx hy ↦ two_mul_lt_of_mem_blocks hFge hpq hx hy
  have hdisj : Set.univ.PairwiseDisjoint fun i ↦ (F (thr F i) : Set ℕ) := by
    intro p _ q _ hpq
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have := hsep p q x x hlt hx hy
      omega
    · have := hsep q p x x hgt hy hx
      omega
  have h0 : 0 ∉ ⋃ i, (F (thr F i) : Set ℕ) := by
    simp only [Set.mem_iUnion, not_exists]
    intro i hi
    have := hFge _ _ hi
    have := thr_pos F i
    omega
  have hns := not_summable_of_tsum_eq_top h0
    (tsum_iUnion_blocks_eq_top hδ0 hdisj fun i ↦ hFsum (thr F i))
  -- A progression of length `K ≥ k + 1` inside `B`.
  obtain ⟨K, hK, S, hSB, a, d, hS⟩ := (h3 _ hns).forall_exists_of_atTop (k + 1)
  have hd : 0 < d := pos_of_isAPOfLengthWith (by omega) hS
  have hmem : ∀ n, n ≤ k → ∃ i, a + n * d ∈ (F (thr F i) : Set ℕ) := by
    intro n hn
    have hnS : a + n * d ∈ S := by
      rw [hS.2]
      exact ⟨n, by exact_mod_cast (by omega : n < K), rfl⟩
    exact Set.mem_iUnion.mp (hSB hnS)
  -- All its terms but the first lie in one block, which has no `k`-term progression.
  obtain ⟨i, hi⟩ := ap_subset_block hsep hd (by omega) hmem
  have hT : {(a + d) + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} ⊆ (F (thr F i) : Set ℕ) := by
    rintro x ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    have hmem' := hi (n + 1) (by omega) (by omega)
    have heq : a + (n + 1) * d = a + d + n • d := by
      rw [smul_eq_mul]
      ring
    rw [← heq]
    exact hmem'
  have hle : (k : ℕ∞) ≤ 1 := hFfree _ _ hT (isAPOfLength_of_pos (a + d) hd k)
  have hle' : k ≤ 1 := by exact_mod_cast hle
  omega

/-- Assume Erdős Problem 3. Then `f k` is finite for every `k ≥ 3`. -/
theorem finite_extremal_sums
    (h3 : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, IsAPOfLength S k) :
    ∀ k : ℕ, 3 ≤ k → f k < ⊤ := by
  intro k hk
  obtain ⟨N, hN⟩ := uniform_tail h3 k hk 1 one_pos
  -- The part of `A` below `N` contributes at most `C = ∑_{1 ≤ n < N} 1 / n`, the rest at most `1`.
  have hC : ∑ n ∈ Finset.Ico 1 N, ((n : ℕ) : ℝ≥0∞)⁻¹ < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun n hn ↦ ?_
    have hn0 : 0 < n := (Finset.mem_Ico.mp hn).1
    exact ENNReal.inv_lt_top.mpr (by exact_mod_cast hn0)
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hC, ENNReal.one_lt_top⟩)
  refine iSup_le fun A ↦ iSup_le fun h0 ↦ iSup_le fun hfree ↦ ?_
  have hA : A = (A ∩ {n | n < N}) ∪ (A ∩ {n | N ≤ n}) := by
    ext n
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_or_ge n N with h' | h'
      exacts [Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩]
    · rintro (h | h) <;> exact h.1
  have h1 : reciprocalSum (A ∩ {n | n < N}) ≤ ∑ n ∈ Finset.Ico 1 N, ((n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.tsum_subtype' (Finset.Ico 1 N) (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹)]
    refine ENNReal.tsum_mono_subtype (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹) ?_
    rintro n ⟨hnA, hnN⟩
    have hn0 : n ≠ 0 := fun h ↦ h0 (h ▸ hnA)
    have hnN' : n < N := hnN
    simp only [Finset.coe_Ico, Set.mem_Ico]
    omega
  have h2 : reciprocalSum (A ∩ {n | N ≤ n}) < ENNReal.ofReal 1 :=
    hN _ (fun h ↦ h0 h.1) (fun t ht ↦ hfree t (ht.trans Set.inter_subset_left)) fun n hn ↦ hn.2
  rw [ENNReal.ofReal_one] at h2
  calc reciprocalSum A
      = reciprocalSum ((A ∩ {n | n < N}) ∪ (A ∩ {n | N ≤ n})) := by rw [← hA]
    _ ≤ reciprocalSum (A ∩ {n | n < N}) + reciprocalSum (A ∩ {n | N ≤ n}) :=
        ENNReal.tsum_union_le (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹) _ _
    _ ≤ ∑ n ∈ Finset.Ico 1 N, ((n : ℕ) : ℝ≥0∞)⁻¹ + 1 := add_le_add h1 h2.le

end Erdos169Proof
