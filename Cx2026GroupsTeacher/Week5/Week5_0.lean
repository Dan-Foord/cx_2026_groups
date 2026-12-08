/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Cx2026GroupsTeacher.Week4.Week4_1
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Use
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Data.ZMod.Basic
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# Sets of subsets and partitions

Given a set $`S`, we can construct a set of subsets of $`S`.

We'll go on to consider _partitions_ of $`S`. A partition of $`S` is a set $`A` of non-empty subsets
of $`S` such that:

* Every element of $`S` is in some element of $`A`
* Any two distinct distinct elements of $`A` are disjoint (have no comment element)
-/

namespace cx_2026

variable {G : Type*} [Group G] (K : Subgroup G)

NewTactic exact rw have use sorry calc
NewTheorem Nat.card_prod Nat.card_congr Nat.mul_comm Exists.intro

public section

-- set_option course.checkProofs true

NewTactic intro ring norm_num linarith obtain

NewTheorem dvd_def propext

open scoped Pointwise


def S : Finset ℕ := {1, 2, 3, 4, 5, 6}

def A : Finset (Finset ℕ) :=
  {{1, 2, 3}, {3, 4, 5}, {4, 5, 6}}


/-!
We've discussed what it means for two types to be _equivalent_. There is also a notion of the
cardinality of a finite set, which is a natural number. Two sets have the same cardinality if and
only of the corresponding types are equivalent.

Here, we evaluate `S.card`, the cardinality of `S`. This is `6`. We then calculate the sum of
cardinalities of elements of `A`. This is `9`.
-/

#eval S.card
#eval ∑ B ∈ A, B.card


/-!
Note that the _union_ of all elements of $`A` is $`S`. We compute this below.
-/

#eval decide (A.biUnion id = S)

/-!
## Exercise 0.1

Modify the definition of $`A_1` below so that

1. the $`S` is the union of the elements of $`A_1`,
2. the cardinality of $`S` equals the sum of the cardinalities of the elements of $`A_1`,
3. None of the elements of $`A_1` are the empty set.
-/

def A₁ : Finset (Finset ℕ) :=
  {∅, {1, 2, 4, 5}, {4, 5, 6}}

#eval decide (A₁.biUnion id = S)
#eval decide (S.card = ∑ B ∈ A₁, B.card)
#eval decide (¬ ∃ B ∈ A₁, B = ∅)

/-!
## Partitions

Given a set $`S`, a _partition_ of $`S` is a set $`A` of subsets of $`S` such that

1. $`A` does not contain the emptyset,
2. the union of the elements of $`A` equals $`S`,
3. distinct elements of $`A` are disjoint (contain no common element).

One can show that if $`A` is a partition of $`S` (and if $`S` is finite), then the cardinality of
$`S` equals the sum of the cardinalities of the elements of $`A`.
-/


/-!
## Every element of `G` belongs to a coset
-/

lemma coset_union (z : G) : ∃ (g : G), z ∈ (g • K : Set G) := by
  use z
  rw [mem_leftCoset_iff]
  simp
  done


lemma cosets_disjoint (g1 g2 : G)
  (h : ∃ (z : G), z ∈ (g1 • K : Set G) ∩ (g2 • K)) : (g1 • K : Set G) = g2 • K := by
  ext x
  constructor
  · intro h1
    rw [mem_leftCoset_iff] at *
    obtain ⟨z, hz⟩ := h
    obtain ⟨hz1, hz2⟩ := hz
    rw [mem_leftCoset_iff] at *
    set k := g1⁻¹ * x
    set k1 := g1⁻¹ * z
    set k2 := g2⁻¹ * z
    have heqn : g2⁻¹ * x = k2 * k1⁻¹ * k := by simp [k, k1, k2]
    rw [heqn]
    apply K.mul_mem
    · apply K.mul_mem
      · exact hz2
      apply K.inv_mem
      exact hz1
    exact h1
  sorry
  done

end

end cx_2026
