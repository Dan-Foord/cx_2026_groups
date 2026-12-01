/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linter.MinImports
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

Lean writes $`gS` as `g • S`. For an additive group, Lean writes $`g + S` as `g +ᵥ S`.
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

def S : Set (ZMod 12) := {0, 1, 3}

/-!
To test whether $`x` belongs to $`g + S`, subtract $`g` and check whether the
result is 0, 1, or 3. This lets Lean filter the residues from 0 to 11 by membership
in the translate.
-/

instance (g x : ZMod 12) : Decidable (x ∈ g +ᵥ S) := by
  rw [mem_leftAddCoset_iff, S]
  infer_instance

def mod12Elements (A : Set (ZMod 12)) [DecidablePred (· ∈ A)] : List ℕ :=
  (List.range 12).filter (fun x => (x : ZMod 12) ∈ A)

#eval mod12Elements ((0 : ZMod 12) +ᵥ S)
#eval mod12Elements ((1 : ZMod 12) +ᵥ S)
#eval mod12Elements ((2 : ZMod 12) +ᵥ S)
#eval mod12Elements ((8 : ZMod 12) +ᵥ S)

/-!
Each translate has three elements. The first two are distinct and both contain 1.
-/

end mod12

/-!
## Computing translates under multiplication modulo 5

The invertible residues modulo 5 are 1, 2, 3, and 4. They form the group
`(ZMod 5)ˣ` under multiplication. Take $`T = \{1,2\}`.
-/

def T : Set (ZMod 5)ˣ := {u | (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 2}

/-!
The membership test multiplies on the left by $`g^{-1}` and checks whether the
result is 1 or 2. The function `mod5Elements` lists which of the four units
belong to the given set.
-/

instance (g x : (ZMod 5)ˣ) : Decidable (x ∈ g • T) := by
  rw [mem_leftCoset_iff, T, Set.mem_ofPred_eq]
  infer_instance

def mod5Units : List (ZMod 5)ˣ :=
  [1, ZMod.unitOfCoprime 2 (by decide), ZMod.unitOfCoprime 3 (by decide), -1]

def mod5Elements (A : Set (ZMod 5)ˣ) [DecidablePred (· ∈ A)] : List ℕ :=
  (mod5Units.filter (fun x => x ∈ A)).map (fun x => (x : ZMod 5).val)

#eval mod5Elements ((1 : (ZMod 5)ˣ) • T)
#eval mod5Elements ((-1 : (ZMod 5)ˣ) • T)

end cx_2026
