/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Mathlib.GroupTheory.Coset.Basic
public import Cx2026GroupsTeacher.Week2.Week2_2
import Mathlib.Tactic.Use
import Mathlib
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# Cardinality and invertible functions

What does it means for sets $`S` and $`T` to have the same size? It means we can establish a
one-to-one correspondence between the elements of $`S` and the elements of $`T`.

That is, there is some function $`f : S \to T` and a function $`g : T \to S` that are inverses of
each other.

So $`g \circ f : S \to S` is the identity function on $`S` and $`f \circ g : T \to S` is the
identity function on $`T`.

Let $`S` and $`T` be sets. An function $`f : S \to T` is said to be _injective_ if for all $`s_1,
s_2 \in S`, if $`f(s_1) = f(s_2)`, then $`s_1 = s_1`.

Below, we use the {tactic}`grind` tactic: a very powerful tactic that can automatically construct
certain proofs. Here, we use it to deduce a proof of $`s_1 = s_2` given that $`2s_1 = 2s_2`.
-/


open Function

namespace cx_2026

set_option linter.unusedTactic false

/-!
For example, let $`f : ℤ \to ℤ` be 

-/

section injective_examples

def f (x : ℤ) : ℤ := 2 * x

example : Injective f := by
  unfold Injective
  show ∀ (s1 s2 : ℤ), f (s1) = f (s2) → s1 = s2
  intro s1 s2 h
  unfold f at h
  grind
  done

end injective_examples


/-!
## Example 0.1

Prove that if $`f : S \to T` and $`g : T \to U` are injective functions, then so is the composition
$`g ∘ f : S \to U`.
-/

section injective

set_option course.checkProofs true

NewTactic unfold show intro

variable (S T U : Type*) (f : S → T) (g : T → U)

example : Injective (g ∘ f) := by
  unfold Injective
  show ∀ (s1 s2 : S), (g ∘ f) (s1) = (g ∘ f) (s2) → s1 = s2
  intro s1 s2 h

  sorry
  done

end injective

/-!
# Left cosets and the partition

Fix a subgroup $`H` of a group $`G`. The left coset $`gH` is the set of elements
$`gh` with $`h\in H`. Lean writes this as `g • (H : Set G)`. The type annotation
tells Lean to treat the subgroup as a set. The word *left* refers to where we
put the translating element $`g`.

In the integers modulo 12, translating the subgroup from Week 3 gives these sets.

* $`0+H=\{0,3,6,9\}`
* $`1+H=\{1,4,7,10\}`
* $`2+H=\{2,5,8,11\}`

Which of these sets is $`8+H`? Each residue belongs to exactly one of the three
sets. We will prove the corresponding statement for every group and subgroup.
-/

namespace cx_2026

variable {G : Type*} [Group G] (H : Subgroup G)

NewTactic constructor intro exact apply rcases use change rfl "·"
NewTheorem Subgroup.one_mem Subgroup.mul_mem Subgroup.inv_mem one_mem mul_mem inv_mem
NewTheorem Iff.intro Iff.mp Iff.mpr Exists.intro And.intro Exists.casesOn And.casesOn
NewTheorem cx_2026.inv_inv

public section

set_option course.checkProofs true

end

end cx_2026
