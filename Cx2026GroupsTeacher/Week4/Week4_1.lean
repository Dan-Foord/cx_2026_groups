/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Linter.MinImports
meta import Cx2026GroupsAuthoring
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# All cosets of H have the same cardinality

Let $`G` be a group and let $`H` be a subgroup of $`G`. The left coset $`gH` is the set of all
elements $`gh` where $`g \in G` and $`h \in H`.

The aim of this file is to show that all cosets of $`H` have the same cardinality. Specifically, we
will show that for every $`g \in G`, we have $`gH \simeq H`, using the notation of the previous
file.
-/

teacher_only in
#import_bumps

set_option linter.unusedTactic false

open Function

open scoped Pointwise

namespace cx_2026

set_option linter.unusedTactic false




end cx_2026
