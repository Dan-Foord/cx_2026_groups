/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linter.MinImports
meta import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
meta import Mathlib.Data.Finset.Sort
meta import Mathlib.Data.ZMod.Basic
meta import Cx2026GroupsAuthoring
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# All left translates of a set have the same cardinality

Let $`G` be a group and let $`S` be a subset of $`G`. For $`g \in G`, the left translate
$`gS` is the set of all elements $`gs` where $`s \in S`. When $`S` is a subgroup, this
translate is called a left coset.

The aim of this file is to show that all left translates of $`S` have the same cardinality.
For every $`g \in G`, we have $`gS \simeq S`, using the notation of the previous file.

In Lean we write $`gS` as `g • S`. For an additive group, we write $`g + S` as `g +ᵥ S`.
-/

teacher_only in
#import_bumps

set_option linter.unusedTactic false

open scoped Pointwise
namespace cx_2026

/-!
## Computing translates modulo 12

The additive group is `ZMod 12`. Consider the subset $`S = \{0, 1, 3\}` of `ZMod 12`.
-/
section mod12

def S : Finset (ZMod 12) := {0, 1, 3}

/-!
Here are some left translates of `S`. Note that they all have the same size.
-/

#eval (0 : ZMod 12) +ᵥ S
#eval (1 : ZMod 12) +ᵥ S
#eval (2 : ZMod 12) +ᵥ S
#eval (8 : ZMod 12) +ᵥ S

end mod12

/-!
## Computing translates under multiplication modulo 5

The invertible residues modulo 5 are 1, 2, 3, and 4. They form the group
`(ZMod 5)ˣ` under multiplication. Take $`T = \{1,2\}`.
-/
section mod5x

def T : Finset (ZMod 5)ˣ := {1, ZMod.unitOfCoprime 2 (by decide)}

local instance : Repr (ZMod 5)ˣ where
  reprPrec u prec := reprPrec (u : ZMod 5) prec

/-!
Here are the left translates `1 • T` and `-1 • T`.
-/

#eval (1 : (ZMod 5)ˣ) • T
#eval (-1 : (ZMod 5)ˣ) • T

end mod5x

open Function

variable {G : Type*} [Group G] (S : Set G) (g : G)

def left_translate (s : S) : (g • S : Set G) := by
  refine ⟨g * s.val, ?_⟩
  exact mem_leftCoset g s.property


def undo_left_translate (h : (g • S : Set G)) : S := by
  obtain ⟨x, hx⟩ := h
  rw [mem_leftCoset_iff] at hx
  refine ⟨g⁻¹ * x, hx⟩

public def S_equiv_gS : S ≃ (g • S : Set G) where
  toFun := left_translate S g
  invFun := undo_left_translate S g
  left_inv := by
    dsimp [LeftInverse]
    dsimp [left_translate, undo_left_translate]
    intro s
    simp
  right_inv := by
    dsimp [RightInverse, LeftInverse]
    dsimp [left_translate, undo_left_translate]
    intro s
    simp

end cx_2026
