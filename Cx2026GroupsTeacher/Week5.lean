/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

import Cx2026GroupsTeacher.Week5.Week5_0

set_option doc.verso.module true

/-!
# Week 5

So far, we have proved that for every subset $`S` of a group $`G`, all the cosets of $`S` have the
same cardinality.

This week we will prove that if $`H` is a subgroup of $`G`, then the left cosets of $`H` form a
_partition_ of $`G`. That is, we have that (1) distinct cosets are disjoint (have no element in
common) and (2) the union of the cosets of $`H` is $`G`.

But each coset has the same size, thus, for a finite group $`G`, we have $`|G| = |H| |G : H|`,
where $`|G : H|` denotes the number of distinct left cosets of $`H`.

This is Lagrange's theorem.
-/
