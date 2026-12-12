/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OhbaNRW.Counting
public import OhbaNRW.Singletons

/-!
# The final counting argument (Noel–Reed–Wu, §4 after Lemma 4.1) — WORK IN PROGRESS

`MinCex.false_of_maximal`: a minimal counterexample with maximal lists does not exist.

**TODO (sorry):** Corollary 4.5, Lemma 4.6 (fewer than `b` frequent colours), Corollaries
4.7 and 4.8, inequality (4.2), Proposition 4.9, the choice of `c*`, `X`, `Z`, `Y`, `c'`, and
Propositions 4.12 and 4.13; see `BLUEPRINT.md` §5. Available: `MinCex.frequent_mem_singleton`
(Lemma 4.1), `MinCex.card_cols_sub_le_singletons` (Proposition 4.3), `MinCex.card_frequent_lt`,
`MinCex.false_of_claim24`, `MinCex.exists_surjective`.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- A minimal counterexample with maximal lists does not exist (§4). -/
theorem false_of_maximal [Nonempty C] (h : MinCex p S L k) (hmax : IsMaximalBad p S L) :
    False := by
  -- TODO(NRW §4: C4.5, L4.6, C4.7, C4.8, (4.2), P4.9, P4.12, P4.13).
  sorry

end MinCex

end OhbaNRW
