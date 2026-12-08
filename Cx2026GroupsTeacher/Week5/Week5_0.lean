/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Cx2026GroupsTeacher.Week4.Week4_1
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Use
meta import Mathlib.Algebra.BigOperators.Group.Finset.Defs
meta import Mathlib.Algebra.Group.Nat.Defs
meta import Mathlib.Data.Finset.Card
meta import Mathlib.Data.Finset.Union
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# Lagrange's theorem

In Week 4 we used left translation to compare the size of a coset with the
size of its subgroup. This week we will show that the left cosets partition
the group, then use their common size to prove Lagrange's theorem.
-/

namespace cx_2026

public section

open scoped Pointwise


def S : Finset ℕ := {1, 2, 3, 4, 5, 6}

def A : Finset (Finset ℕ) :=
  {{1, 2, 3}, {3, 4, 5}, {4, 5, 6}}


/-!
## Exercise 0.1 — Counting subsets

Before reading the outputs, list the elements of the union of $`A`. Predict
the value of `S.card` and the sum of the sizes of the subsets in $`A`.
Which elements account for the difference? How many times is each counted?

`A.biUnion id` takes the union of the finsets in `A`. Use the three
evaluations to check your predictions.
-/

#eval S.card
#eval ∑ B ∈ A, B.card
#eval decide (A.biUnion id = S)

/-!
## Exercise 0.2 — Repairing the partition

A partition of $`S` is a collection of nonempty subsets of $`S` whose union
is $`S` and whose distinct members are disjoint. Each element of $`S` belongs
to exactly one part, so the sizes of the parts add up to the size of $`S`.

Which element of $`S` is missing from $`A_1`? Which elements are counted
twice? Edit `A₁` to make it a partition of $`S`, then check that all three
evaluations return `true`.
-/

def A₁ : Finset (Finset ℕ) :=
  {∅, {1, 2, 4, 5}, {4, 5, 6}}

#eval decide (A₁.biUnion id = S)
#eval decide (S.card = ∑ B ∈ A₁, B.card)
#eval decide (¬ ∃ B ∈ A₁, B = ∅)

teacher_only in
example :
    let parts : Finset (Finset ℕ) := {{1, 2, 4, 5}, {3, 6}}
    parts.biUnion id = S ∧ S.card = ∑ B ∈ parts, B.card ∧
      (¬ ∃ B ∈ parts, B = ∅) := by
  decide

variable {G : Type*} [Group G] (K : Subgroup G)

/-!
## Exercise 0.3 — Covering the group

Let $`z\in G`$. Which coset can you choose to guarantee that it contains
$`z`? Start with `use` to give the representative. Then rewrite membership
with {name}`mem_leftCoset_iff` and use inverse cancellation and `K.one_mem`.

How does the same argument show that every coset is nonempty?
-/

lemma coset_union (z : G) : ∃ (g : G), z ∈ (g • K : Set G) := by
  sorry

teacher_only in
example (z : G) : ∃ (g : G), z ∈ (g • K : Set G) := by
  use z
  rw [mem_leftCoset_iff, inv_mul_cancel]
  exact K.one_mem

/-!
## Exercise 0.4 — Cosets that meet

Suppose $`z` lies in both $`g_1K` and $`g_2K`. Start with any $`x\in g_1K`.
The membership criterion gives three elements of $`K`:
$`k = g_1^{-1}x`, $`k_1 = g_1^{-1}z` and $`k_2 = g_2^{-1}z`.
To show that $`x\in g_2K`, we need $`g_2^{-1}x\in K`.

Which adjacent factors cancel when you expand $`k_2 k_1^{-1} k`?
After rewriting by the resulting identity, prove membership using
`K.mul_mem` and `K.inv_mem`.
-/

lemma coset_subset_of_common_member (g1 g2 z : G)
    (hz1 : z ∈ (g1 • K : Set G)) (hz2 : z ∈ (g2 • K : Set G)) :
    (g1 • K : Set G) ⊆ g2 • K := by
  intro x hx
  rw [mem_leftCoset_iff] at hx hz1 hz2 ⊢
  have heqn : g2⁻¹ * x = (g2⁻¹ * z) * (g1⁻¹ * z)⁻¹ * (g1⁻¹ * x) := by
    simp
  rw [heqn]
  sorry

teacher_only in
private lemma coset_subset_of_common_member_solution (g1 g2 z : G)
    (hz1 : z ∈ (g1 • K : Set G)) (hz2 : z ∈ (g2 • K : Set G)) :
    (g1 • K : Set G) ⊆ g2 • K := by
  intro x hx
  rw [mem_leftCoset_iff] at hx hz1 hz2 ⊢
  have heqn : g2⁻¹ * x = (g2⁻¹ * z) * (g1⁻¹ * z)⁻¹ * (g1⁻¹ * x) := by
    simp
  rw [heqn]
  exact K.mul_mem (K.mul_mem hz2 (K.inv_mem hz1)) hx

/-!
## Exercise 0.5 — The reverse inclusion

To show equality of two sets, `apply Set.Subset.antisymm` asks for the two
inclusions. The first is supplied. What must you swap to get the second?
Explain why this equality means that distinct cosets are disjoint.
-/

lemma cosets_disjoint (g1 g2 : G)
    (h : ∃ z : G, z ∈ (g1 • K : Set G) ∩ (g2 • K)) :
    (g1 • K : Set G) = g2 • K := by
  obtain ⟨z, hz1, hz2⟩ := h
  apply Set.Subset.antisymm
  · exact coset_subset_of_common_member K g1 g2 z hz1 hz2
  · sorry

teacher_only in
example (g1 g2 : G) (h : ∃ z : G, z ∈ (g1 • K : Set G) ∩ (g2 • K)) :
    (g1 • K : Set G) = g2 • K := by
  obtain ⟨z, hz1, hz2⟩ := h
  exact Set.Subset.antisymm
    (coset_subset_of_common_member_solution K g1 g2 z hz1 hz2)
    (coset_subset_of_common_member_solution K g2 g1 z hz2 hz1)

/-!
## Exercise 0.6 — Counting cosets

Suppose $`G` is finite. Let $`C_1,\ldots,C_n` be the distinct left cosets of
$`K`, so that $`n = |G : K|`. Use the preceding exercises to answer these
questions on paper.

1. Why does every element of $`G` occur in at least one $`C_i`?
2. Why can no element of $`G` occur in two different $`C_i`?
3. If $`C_i = g_i K`, which map from Week 4 shows that $`|C_i| = |K|`?

## Exercise 0.7 — Lagrange's theorem

Write a proof of $`|K| \mid |G|` using your answers. First express $`|G|`
as a sum of coset sizes, then simplify the sum. What natural number witnesses
the divisibility? Why must you count distinct cosets?

### Putting the argument together

By Exercise 0.3 the cosets cover $`G`, and by Exercise 0.5 two cosets with
a common element are equal. Thus every element contributes to exactly one
term of the sum $`|C_1| + \cdots + |C_n|`.

For each $`C_i = g_i K`, the Week 4 bijection sends $`k\in K` to
$`g_i k\in C_i`, with inverse $`x \mapsto g_i^{-1}x`. Each term in the
sum therefore equals $`|K|`. There are $`n` terms, so
$`|G| = |C_1| + \cdots + |C_n| = |K|\cdot n`. The number of distinct
cosets is the witness that $`|K|` divides $`|G|`.

Week 6 formalises this counting argument in Lean.
-/


end

end cx_2026
