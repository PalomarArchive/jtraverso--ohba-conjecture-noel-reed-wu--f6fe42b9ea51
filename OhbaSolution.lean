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
`K222_three_choosable` (`OhbaNRW/Sanity.lean`) are proved in the library; `minCex_card_eq` and
`minCex_card_cols_lt` unpack the structure `MinCex` of `OhbaNRW/MinCex.lean`
(`MinCex.card_eq`, `MinCex.card_cols_lt`).

The definitions are those of the dependency (`ListColourable`, `ChoosableWith`:
`LeanPool/K5MinorFreeChoosability/Basic.lean` of jtraverso/planar-list-colouring,
PALOMAR-2026-10-15-000005 v2) and of the library (`IsAcceptable`, `Colourable`, `numParts`,
`OhbaBelow`: `OhbaNRW/Basic.lean`; `cols`: `OhbaNRW/MinCex.lean`; `cocktailParty`:
`OhbaNRW/Sanity.lean`).
-/

@[expose] public section

open Finset

namespace OhbaNRW

set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- **Corollary 1.12.** A minimal counterexample has exactly `2k + 1` vertices. -/
theorem minCex_card_eq [Nonempty C] (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ)
    (ih : OhbaBelow p #S C) (parts : numParts p S = k) (card_le : #S ≤ 2 * k + 1)
    (list_card : ∀ v ∈ S, k ≤ #(L v)) (not_col : ¬ Colourable p S L) : #S = 2 * k + 1 :=
  (⟨ih, parts, card_le, list_card, not_col⟩ : MinCex p S L k).card_eq

/-- **Corollary 1.9.** A minimal counterexample has fewer colours than vertices. -/
theorem minCex_card_cols_lt [Nonempty C] (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ)
    (ih : OhbaBelow p #S C) (parts : numParts p S = k) (card_le : #S ≤ 2 * k + 1)
    (list_card : ∀ v ∈ S, k ≤ #(L v)) (not_col : ¬ Colourable p S L) :
    #(cols S L) < #S :=
  (⟨ih, parts, card_le, list_card, not_col⟩ : MinCex p S L k).card_cols_lt

end OhbaNRW
