/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OhbaNRW.MinCex

/-!
# The minimal-counterexample step (WORK IN PROGRESS)

`colourable_of_exact`: a complete multipartite graph with exactly `k` parts, at most `2k+1`
vertices and lists of size at least `k`, all of whose smaller vertex sets satisfy Ohba's
statement, is colourable. This is the content of §§1.1–4 of Noel–Reed–Wu; the proved parts
live in `OhbaNRW.MinCex` (and later files), see `BLUEPRINT.md`.

**TODO (sorry):** the contradiction from `MinCex` (§1.13, §2, §3, §4 of the paper).
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- **The minimal-counterexample step.** -/
theorem colourable_of_exact [Nonempty C] (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ)
    (IH : OhbaBelow p #S C) (hk : numParts p S = k) (hS : #S ≤ 2 * k + 1)
    (hL : ∀ v ∈ S, k ≤ #(L v)) : Colourable p S L := by
  by_contra hcon
  have h : MinCex p S L k := ⟨IH, hk, hS, hL, hcon⟩
  have hcard := h.card_eq
  -- TODO(NRW §1.13–§4): derive `False` from the minimal counterexample `h`.
  sorry

end OhbaNRW
