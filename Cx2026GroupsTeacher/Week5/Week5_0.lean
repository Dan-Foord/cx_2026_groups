/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Cx2026GroupsTeacher.Week4.Week4_1
public import Mathlib.GroupTheory.Coset.Card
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

In Lean, `G ⧸ K` is the type of distinct left cosets. For a finite group,
`Nat.card (G ⧸ K)` is the number of parts in our partition. Left translation
gives a bijection between each coset and `K`. Choosing a representative for
each coset lets us combine these bijections into
{name}`Subgroup.groupEquivQuotientProdSubgroup`, an equivalence between `G`
and `(G ⧸ K) × K`.

Use {name}`Nat.card_congr` with this equivalence for the first equality.
Which lemma turns the cardinality of the product into a product of cardinalities?
-/

lemma card_eq_cosets_mul_subgroup [Finite G] :
    Nat.card G = Nat.card (G ⧸ K) * Nat.card K := by
  calc
    Nat.card G = Nat.card ((G ⧸ K) × K) := by sorry
    _ = Nat.card (G ⧸ K) * Nat.card K := by sorry

teacher_only in
private lemma card_eq_cosets_mul_subgroup_solution [Finite G] :
    Nat.card G = Nat.card (G ⧸ K) * Nat.card K := by
  calc
    Nat.card G = Nat.card ((G ⧸ K) × K) :=
      Nat.card_congr Subgroup.groupEquivQuotientProdSubgroup
    _ = Nat.card (G ⧸ K) * Nat.card K := Nat.card_prod _ _

/-!
## Exercise 0.7 — Lagrange's theorem

To prove that `Nat.card K` divides `Nat.card G`, supply a natural number
`n` for which `Nat.card G = Nat.card K * n`. What is the witness in
`card_eq_cosets_mul_subgroup`? Compare the order of the two factors.
-/

theorem lagrange [Finite G] : Nat.card K ∣ Nat.card G := by
  sorry

teacher_only in
example [Finite G] : Nat.card K ∣ Nat.card G := by
  use Nat.card (G ⧸ K)
  rw [card_eq_cosets_mul_subgroup_solution K, Nat.mul_comm]


end

end cx_2026
