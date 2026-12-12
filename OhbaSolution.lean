/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OhbaNRW.Sanity

/-!
# Ohba's conjecture (Noel–Reed–Wu): Solution

The statements of `OhbaChallenge.lean`. `ohba`, `ohba_chromatic_choosable`, `ohba_core`
(`OhbaNRW/Main.lean`), `K33_not_two_choosable`, `cocktailParty_choosable` and
`K222_three_choosable` (`OhbaNRW/Sanity.lean`) are proved in the library; this module only
imports it.

The definitions are those of the dependency (`ListColourable`, `ChoosableWith`:
`LeanPool/K5MinorFreeChoosability/Basic.lean` of jtraverso/planar-list-colouring,
PALOMAR-2026-10-15-000005 v2) and of the library (`IsAcceptable`, `Colourable`, `numParts`:
`OhbaNRW/Basic.lean`; `cocktailParty`: `OhbaNRW/Sanity.lean`).
-/
