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

end

end cx_2026
