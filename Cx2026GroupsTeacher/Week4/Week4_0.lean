/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter.MinImports
public import Cx2026GroupsTeacher.Week3.Week3_1
meta import Cx2026GroupsAuthoring
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# Cardinality and invertible functions

What does it mean for sets $`S` and $`T` to have the same size? It means we can establish a
one-to-one correspondence between the elements of $`S` and the elements of $`T`.

That is, there is some function $`f : S \to T` and a function $`g : T \to S` that are inverses of
each other.

So $`g \circ f : S \to S` is the identity function on $`S` and $`f \circ g : T \to T` is the
identity function on $`T`.

For such sets $`S` and $`T`, we say that $`S` is _equivalent_ to $`T`, written $`S \simeq T` or that
$`S` and $`T` have the same _cardinality_.
-/

teacher_only in
#import_bumps

set_option linter.unusedTactic false

/-!
As a first example, we'll prove something blindingly obvious: the set $`ℤ` of integers has the same
cardinality as itself. The most natural proof is to use the identity function in each direction.

To keep track of the two directions, write $`X = ℤ` and $`Y = ℤ`.
We'll show that $`X` and $`Y` have the same size by providing four pieces of data.

1. The function $`\operatorname{id}_X : X \to Y`, which maps each $`x \in X` to $`x`.
2. The function $`\operatorname{id}_Y : Y \to X`, which maps each $`y \in Y` to $`y`.
3. The left inverse property. For every $`x \in X`,
   $`\operatorname{id}_Y(\operatorname{id}_X(x)) = \operatorname{id}_Y(x) = x`.
4. The right inverse property. For every $`y \in Y`,
   $`\operatorname{id}_X(\operatorname{id}_Y(y)) = \operatorname{id}_X(y) = y`.

Together these give an equivalence $`X \simeq Y`. In Lean, `X ≃ Y` is notation for `Equiv X Y`,
whose fields `toFun`, `invFun`, `left_inv`, and `right_inv` correspond to the four items above.
-/

open Function

NewTactic dsimp show rfl
namespace cx_2026

-- set_option course.checkProofs true

/-!
I'll start the Lean proof by writing abbreviations for the objects we are deadling with. The
abbreviations aren't necessary but they help distinguish between different instances of the same
quantity.
-/

section ZZ

abbrev X := ℤ

abbrev Y := ℤ

abbrev idX (x : X) : Y := x

abbrev idY (y : Y) : X := y

/-!
We can evaluate the identity function on `X` at the value `45` to give `45`.
-/

#eval idX 45

/-!
Complete the following proof that `X ≃ Y`.
-/

example : X ≃ Y where
  toFun := idX
  invFun := idY
  right_inv := by
    dsimp only [RightInverse, LeftInverse]
    show ∀ (y : Y), idX (idY y) = y
    intro y
    rfl
  left_inv := by
    dsimp only [LeftInverse]
    sorry

end ZZ

/-!
Below we show a more interesting result: there are are as many natural numbers (for Lean these are
the non-negative integers) as there are integers!

To start with, we define a function from natural numbers to integers called `NatToInt`.

It sends each even number $`n` to $`n/2`. Each odd number $`n` is send to $`-(n-1)/2 - 1`

There is a subtlety in the definition of the function. In the expression `let k : ℤ := n / 2`,
the `n / 2` is integer division. It rounds down. Thus `5 / 2 = 2`.
-/

def NatToInt (n : ℕ) : ℤ :=
  let k : ℤ := n / 2
  if n % 2 = 0 then k else -k - 1

/-!
We can compute with this function `NatToInt` using the `#eval` command:
-/

#eval NatToInt 6
#eval NatToInt 3

/-!
We can eval evaluate this function over the range of natural numbers from 0 to 9.
-/

#eval (List.range 10).map NatToInt

#eval (List.range 10).map fun n => (n, NatToInt n)

/-!
What about the inverse function?
-/

def IntToNat (m : ℤ) : ℕ :=
  if m ≥ 0 then (2 * m).toNat else sorry

-- #eval (List.range 10).map (IntToNat ∘ NatToInt)

NewTactic let by_cases simp grind ring
NewTheorem congrFun' ite_congr ite_eq_left_of_eq_true eq_self ge_iff_le._simp_1 ite_eq_right_of_eq_false eq_false Int.sub_nonneg._simp_1

example : ℕ ≃ ℤ where
  toFun := NatToInt
  invFun := IntToNat
  left_inv := by
    dsimp [Function.LeftInverse, NatToInt]
    intro n
    let k : ℤ := n /2
    dsimp [IntToNat]
    by_cases h : n % 2 = 0
    · simp [h]
      grind
    · simp [h]
      sorry
  right_inv := by
    dsimp [Function.RightInverse, Function.LeftInverse, IntToNat]
    intro m
    dsimp [NatToInt]
    sorry

def EvenInts := {n : ℤ // Even n}

example : ℤ ≃ EvenInts where
  toFun := fun x => ⟨2 * x, ⟨x, by ring⟩⟩
  invFun := fun ⟨y, _⟩ => y/2
  left_inv := by grind
  right_inv := by grind







/-!

## Injectivity

For a function $`f : S \to T` to be _injective_ (or one-to-one) means that for all
$`s_1, s_2 \in S`, if $`f(s_1) = f(s_2)`, then $`s_1 = s_2`.
-/

/-!
For example, let $`f : ℤ \to ℤ` be function given by $`f(x) = 2x`. We'll prove that $`f` is
injective.

By definition, we must show, for all $`s_1, s_2 \in ℤ` that if $`f(s_1) = f(s_2)`,
then $`s_1 = s_2`.

So let $`s_1, s_2 \in ℤ` and assume that $`f(s_1) = f(s_2)`. That is, assume that $`2s_2 = 2s_2`.
Then it follows that $`s_1 = s_2`.

We present this proof in Lean. The {tactic}`grind` tactic is a powerful tool for proof
automation. While you are still learning Lean, use it sparingly.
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

NewTactic unfold show intro sorry done

variable (S T U : Type) (f : S → T) (g : T → U)

example : Injective (g ∘ f) := by
  unfold Injective
  show ∀ (s1 s2 : S), (g ∘ f) (s1) = (g ∘ f) (s2) → s1 = s2
  intro s1 s2 h

  sorry
  done

end injective

end cx_2026
