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

variable {G : Type*} [Group G] (H : Subgroup G)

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



lemma card_eq_cosets_mul_subgroup [Finite G] :
    Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  have e : G ≃ (G ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  calc
    Nat.card G = Nat.card ((G ⧸ H) × H) := by sorry
    _ = Nat.card (G ⧸ H) * Nat.card H := by sorry

teacher_only in
example [Finite G] : Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  have e : G ≃ (G ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  calc
    Nat.card G = Nat.card ((G ⧸ H) × H) := by exact Nat.card_congr e
    _ = Nat.card (G ⧸ H) * Nat.card H := by rw [Nat.card_prod]

NewTheorem card_eq_cosets_mul_subgroup

/-!
## Exercise 0.2

Prove Lagrange's theorem. A proof of `a ∣ b` supplies a number `k` and a proof
that `b = a * k`. Use the number of left cosets as the witness. After applying
Exercise 0.1, check the order of the factors.
-/

lemma lagrange [Finite G] : Nat.card H ∣ Nat.card G := by
  sorry

teacher_only in
example [Finite G] : Nat.card H ∣ Nat.card G := by
  use Nat.card (G ⧸ H)
  rw [card_eq_cosets_mul_subgroup H, Nat.mul_comm]

/-!
## Apply the theorem

Could a group of order 12 have a subgroup of order 5? If a subgroup has order
6, how many distinct left cosets does it have? Explain both answers from the
counting formula.
-/

end

end cx_2026
