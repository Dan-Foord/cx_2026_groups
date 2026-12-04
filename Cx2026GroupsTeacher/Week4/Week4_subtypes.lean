/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

import Mathlib

import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Linter.MinImports
public import Cx2026GroupsTeacher.Week3.Week3_1
meta import Cx2026GroupsAuthoring
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# Working with predicates, sets, and subtypes,  in Lean

Fundamentally, Lean is based on types, not sets. We can define sets in Lean,
but we often need to convert a set into a type. Such a type is called a
_subtype_. In this file, we'll see how to work with subtypes.
-/

teacher_only in
#import_bumps

set_option linter.unusedTactic false

open Function

NewTactic dsimp show rfl
namespace cx_2026

/-!
To start, let's look at the _predicate_ `Even`. By defintion, `Even n` means that `n = r + r` for
some `r`.

Using this definition, we'll prove that $`-8` is an even number.
-/

example : Even (-8) := by
  change ∃ r, -8 = r + r
  use -4
  norm_num
  done

/-!
## Exercise s.1
Prove that $`-22` is an even number
-/

example : Even (-22) := by
  sorry
  done

teacher_only in
example : Even (-22) := by
  change ∃ r, -22 = r + r
  use -11
  norm_num
  done

/-!
## Exercise s.2

Show that if $`n` is an even integer, then so is $`n + 6`.  For this, you can use the tactics `rw`,
`ring`, and `use`.
-/

example (n : ℤ) : Even n → Even (n + 6) := by
  intro h
  obtain ⟨r, hr⟩ := h
  sorry
  done

teacher_only in
example (n : ℤ) : Even n → Even (n + 6) := by
  intro h
  obtain ⟨r, hr⟩ := h
  use r + 3
  rw [hr]
  ring
  done

/-!
From the predicate `Even`, we can create the set of even numbers. Let's call this `EvenSet`
-/

def EvenSet : Set ℤ := {x : ℤ | Even x}

/-!
We prove that $`-8` is an even number. Note that `∈` is typed as `\in`.
-/

example : -8 ∈ EvenSet := by
  change ∃ r, -8 = r + r
  use -4
  norm_num
  done

/-!
## Exercise s.3

Show that if $`n \in \operatorname{EvenSet}`, then $`n + 6 \in \operatorname{EvenSet}`.

What do you notice about this proof compared with the proof that if $`n` is even then so is
$`n + 6`?
-/

example (n : ℤ) : n ∈ EvenSet → EvenSet (n + 6) := by
  intro h
  sorry

/-!
Finally, we introduce the _type_ of even integers.
-/

def EvenInts := {n : ℤ // Even n}

/-!
Let's create a term of type `EvenInts`. To do this, we need to provide two pieces of data:

1. An integer `x` and
2. a proof that `x` is even.

The subtype `EvenInts` is a _structure_. A structure is a compound type that is built from
constructors. We have seen structures before when we looked at the structure `Equiv` (which we
wrote as `≃`)

The `EvenInts` structure also has two constructors.

* `val`, a term of type `ℤ`
* `property`, a proof that `Even val` (equally that `val` is even)

Here is the construction of an element of type `EvenInts`.
-/

example : EvenInts where
  val := 10
  property := by -- and now we prove 10 is even.
    change ∃ r, 10 = r + r
    use 5
    norm_num

/-!
An alternative method for creating an element of type `EvenInts` is to give a tactic-based
construction. We use the `refine` tactic here. `refine ⟨10, ?_⟩` says to Lean, "Create an element
of `EvenInts` where the first constructor (here `val`) is given the value `10` but defer the
definition of the second constructor". It then leaves the task of providing `property`, the proof
that `Even 10`.
-/

example : EvenInts := by
  refine ⟨10, ?_⟩
  change ∃ r, 10 = r + r
  use 5
  norm_num
  done

/-!
A slightly less satisfactory (but much easier) construction uses `grind`.
-/

example : EvenInts := by
  refine ⟨10, ?_⟩
  grind

/-!
We can write this even more rapidly using a term-style proof.
-/

example : EvenInts := ⟨10, by grind⟩

/-!
Now we define a doubling function from `EvenInts` to `EvenInts`
-/

def double : EvenInts → EvenInts := by
  intro x -- Assume `x` is an element of type `EvenInts`
  obtain ⟨n, hn⟩ := x -- Decompose `x` into `n : ℤ` and `hn : Even n`.
  /-
  The `refine` below begins the construction of the return value. It gives `n + 2` to the `val`
  constructor of `EvenInts` and defers the construction of the proof `Even val`.
  -/
  refine ⟨2 * n, ?_⟩
  -- To say `n` is even is to say `∃ r, n = r + r`
  change ∃ r, n = r + r at hn
  -- It remains to show `∃ k, 2 * n = k + k`
  change ∃ k, 2 * n = k + k
  obtain ⟨r, hr⟩ := hn
  use 2 * r
  rw [hr]
  ring

-- We can sense-check our function by applying it to the `EvenInts` value `⟨6, by grind⟩`.

#eval double ⟨6, by grind⟩

/-!
Now we create an adding function that takes two `EvenInts` and formes their sum.
-/

def add : EvenInts → EvenInts → EvenInts := by
  -- The use of `intro ⟨n, hn⟩` below is equivalent to `intro x` followed by `obtain ⟨n, hn⟩ := x`
  intro ⟨n, hn⟩ ⟨m, hm⟩
  change ∃ r, n = r + r at hn
  change ∃ s, m = s + s at hm
  refine ⟨n + m, ?_⟩
  obtain ⟨r, hr⟩ := hn
  obtain ⟨s, hs⟩ := hm
  change ∃ k, n + m = k + k
  use r + s
  rw [hr, hs]
  ring
  done

/-!
We aim to prove that `double n = add n n` for every `n : EvenInts`. To do this, we use the result
`Subtype.ext`. This states that, for any subtype `T`, if `a b : T` and if `a.val = b.val`, then
`a = b`.

We use this backwards to prove `double n = add n n` by converting the task to one of showing
`(double n).val = (add n n).val`. This is an equation involving integers, which we can prove using
`ring`.
-/
example (n : EvenInts) : double n = add n n := by
  apply Subtype.ext
  change 2 * n.val = n.val + n.val
  ring
  done

/-!
## Exercise s.4

Complete the proof below that `add` is commutative. Take inspiration from the proof above.
-/

example (n m : EvenInts) : add n m = add m n := by
  sorry
  done

teacher_only in
example (n m : EvenInts) : add n m = add m n := by
  apply Subtype.ext
  change n.val + m.val = m.val + n.val
  ring
  done

end cx_2026
