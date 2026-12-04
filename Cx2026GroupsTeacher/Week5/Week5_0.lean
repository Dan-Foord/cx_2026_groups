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
# Equivalence relations and partitions
-/

namespace cx_2026

variable {G : Type*} [Group G] (K : Subgroup G)

NewTactic exact rw have use sorry calc
NewTheorem Nat.card_prod Nat.card_congr Nat.mul_comm Exists.intro

public section

-- set_option course.checkProofs true

NewTactic intro ring norm_num linarith obtain

NewTheorem dvd_def propext

/-!
## Equivalence relations

Let $`S` be a set and let

Use {name}`Nat.card_congr` to turn the bijection into an equality of cardinalities.
Then use {name}`Nat.card_prod` to rewrite the cardinality of the product type.
-/

example : Equivalence (fun x y : ℤ => 12 ∣ y - x) where
  refl := by
    intro x
    rw [dvd_def]
    use 0
    linarith
  symm := by
    intro x y hyx
    rw [dvd_def] at *
    obtain ⟨p, hyx1⟩ := hyx
    use -p
    linarith
  trans := by
    intro x y z hyx hzy
    rw [dvd_def] at *
    obtain ⟨p, hyx1⟩ := hyx
    obtain ⟨q, hyx2⟩ := hzy
    use p + q
    linarith

open scoped Pointwise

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


/-!
## Apply the theorem

Could a group of order 12 have a subgroup of order 5? If a subgroup has order
6, how many distinct left cosets does it have? Explain both answers from the
counting formula.
-/

end

end cx_2026
