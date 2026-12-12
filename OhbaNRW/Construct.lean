/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OhbaNRW.NearAcceptable

/-!
# Constructing near-acceptable colourings (Noel–Reed–Wu, §3) — WORK IN PROGRESS

* `MinCex.exists_nearAcc_of_frequent` (**Lemma 3.1**): `k` frequent colours give a
  near-acceptable colouring. **TODO (sorry):** the three-phase greedy argument (Claim 3.2,
  (3.1), (3.2)); see `BLUEPRINT.md` §4.
* `MinCex.card_frequent_lt` (Lemmas 2.3 + 3.1): fewer than `k` colours are frequent.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- **Lemma 3.1.** If `C` contains at least `k` frequent colours, there is a near-acceptable
colouring. -/
theorem exists_nearAcc_of_frequent [Nonempty C] (h : MinCex p S L k) (F : Finset C)
    (hF : F ⊆ cols S L) (hFk : k ≤ #F) (hfreq : ∀ c ∈ F, IsFrequent p S L k c) :
    ∃ f : V → C, IsNearAcc p S L k f := by
  -- TODO(NRW §3, Lemma 3.1): three-phase greedy colouring.
  sorry

/-- Fewer than `k` colours are frequent (Lemmas 2.3 and 3.1). -/
theorem card_frequent_lt [Nonempty C] (h : MinCex p S L k) (F : Finset C)
    (hF : F ⊆ cols S L) (hfreq : ∀ c ∈ F, IsFrequent p S L k c) : #F < k := by
  by_contra hk
  obtain ⟨f, hf⟩ := h.exists_nearAcc_of_frequent F hF (not_lt.1 hk) hfreq
  exact h.false_of_nearAcc hf

end MinCex

end OhbaNRW
