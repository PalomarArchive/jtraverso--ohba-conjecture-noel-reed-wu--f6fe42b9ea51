/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Ohba's conjecture (Noel–Reed–Wu): Challenge

J. A. Noel, B. A. Reed, H. Wu, *A proof of a conjecture of Ohba*, J. Graph Theory 79 (2015)
(arXiv:1211.1999).

**Theorem (Ohba's conjecture).** If `|V(G)| ≤ 2χ(G) + 1` then `ch(G) = χ(G)`.

Definitions (stated verbatim as in the dependency and the library; this file imports only
Mathlib):

* `LeanPool.K5MinorFreeChoosability.ListColourable G L`: a proper colouring `G.Coloring C`
  choosing every colour from its list `L v`; `ChoosableWith G C k`: every list assignment over
  the colour type `C` with lists of size at least `k` admits such a colouring
  (from jtraverso/planar-list-colouring, PALOMAR-2026-10-15-000005 v2).
* Complete multipartite graphs: a part map `p : V → ℕ` and a vertex set `S : Finset V`, with
  `u ~ v` iff `p u ≠ p v`. `IsAcceptable p S L f`: `f` chooses from the lists on `S` and is
  proper; `Colourable p S L`: some acceptable `f`; `numParts p S`: the number of parts met by `S`;
  `OhbaBelow p n C`: Ohba's statement for every vertex set of size `< n` (same part map, lists
  over `C`); `cols S L`: the union of the lists on `S`.
* `cocktailParty k`: the complete `k`-partite graph with parts of size two, on `Fin k × Fin 2`.

Statements:

* `OhbaNRW.ohba`: a `k`-colourable graph on at most `2k+1` vertices is `k`-choosable over every
  colour type.
* `OhbaNRW.ohba_chromatic_choosable`: if `|V| ≤ 2χ(G)+1` (`χ` read as a natural number through
  `ENat.toNat`), `G` is `χ(G)`-choosable over every colour type, and `G` is not `k`-choosable
  with `k` colours `Fin k` for any `k < χ(G)`; i.e. `ch(G) = χ(G)`.
* `OhbaNRW.ohba_core`: the complete multipartite form (Ohba's statement for lists of a
  complete multipartite graph with at most `k` parts and at most `2k+1` vertices).
* `OhbaNRW.minCex_card_eq` (Corollary 1.12) and `OhbaNRW.minCex_card_cols_lt`
  (Corollary 1.9): a minimal counterexample (exactly `k` parts, at most `2k+1` vertices, lists of
  size `≥ k`, not colourable, every smaller vertex set fine) has exactly `2k+1` vertices and fewer
  colours than vertices. By `ohba_core` no such counterexample exists; these are the paper's
  intermediate statements, proved before the main theorem.
* `OhbaNRW.K33_not_two_choosable`: `K_{3,3}` (`6 > 2·2+1` vertices) is not 2-choosable.
* `OhbaNRW.cocktailParty_choosable`, `OhbaNRW.K222_three_choosable`: `K_{2,…,2}` with `k`
  parts is `k`-choosable (Erdős–Rubin–Taylor), in particular `K_{2,2,2}` is 3-choosable.
-/

@[expose] public section

namespace LeanPool.K5MinorFreeChoosability

variable {V C : Type*}

/-- A native proper colouring choosing its colour from the assigned finite list. -/
def ListColourable (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ c : G.Coloring C, ∀ v, c v ∈ L v

/-- Choosability for all lists over a specified, arbitrary colour type. -/
def ChoosableWith (G : SimpleGraph V) (C : Type*) (k : ℕ) : Prop :=
  ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) → ListColourable G L

end LeanPool.K5MinorFreeChoosability

open Finset

namespace OhbaNRW

section Basic

variable {V C : Type*}

/-- `f` is an acceptable colouring of the complete multipartite graph with part map `p` on the
vertex set `S`, for the lists `L`. -/
def IsAcceptable (p : V → ℕ) (S : Finset V) (L : V → Finset C) (f : V → C) : Prop :=
  (∀ v ∈ S, f v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → f u ≠ f v

/-- The complete multipartite graph `(p, S)` is `L`-colourable. -/
def Colourable (p : V → ℕ) (S : Finset V) (L : V → Finset C) : Prop :=
  ∃ f : V → C, IsAcceptable p S L f

/-- The number of parts of the complete multipartite graph `(p, S)`. -/
def numParts (p : V → ℕ) (S : Finset V) : ℕ := #(S.image p)

/-- Ohba's statement for every vertex set of size less than `n` (same part map). -/
def OhbaBelow (p : V → ℕ) (n : ℕ) (C : Type*) : Prop :=
  ∀ (S : Finset V) (L : V → Finset C) (k : ℕ), #S < n → numParts p S ≤ k → #S ≤ 2 * k + 1 →
    (∀ v ∈ S, k ≤ #(L v)) → Colourable p S L

end Basic

section MinCex

set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- The set of all colours `C = ⋃_{v ∈ S} L(v)`. -/
def cols (S : Finset V) (L : V → Finset C) : Finset C := S.biUnion L

/-- **Corollary 1.12.** A minimal counterexample has exactly `2k + 1` vertices. -/
theorem minCex_card_eq [Nonempty C] (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ)
    (ih : OhbaBelow p #S C) (parts : numParts p S = k) (card_le : #S ≤ 2 * k + 1)
    (list_card : ∀ v ∈ S, k ≤ #(L v)) (not_col : ¬ Colourable p S L) : #S = 2 * k + 1 := by
  sorry

/-- **Corollary 1.9.** A minimal counterexample has fewer colours than vertices. -/
theorem minCex_card_cols_lt [Nonempty C] (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ)
    (ih : OhbaBelow p #S C) (parts : numParts p S = k) (card_le : #S ≤ 2 * k + 1)
    (list_card : ∀ v ∈ S, k ≤ #(L v)) (not_col : ¬ Colourable p S L) :
    #(cols S L) < #S := by
  sorry

end MinCex

section Main

open LeanPool.K5MinorFreeChoosability

variable {V C : Type*}

/-- **Ohba's statement for complete multipartite graphs.** -/
theorem ohba_core [DecidableEq V] [DecidableEq C] [Nonempty C] (p : V → ℕ) (S : Finset V)
    (L : V → Finset C) (k : ℕ) (hp : numParts p S ≤ k) (hS : #S ≤ 2 * k + 1)
    (hL : ∀ v ∈ S, k ≤ #(L v)) : Colourable p S L := by
  sorry

/-- **Ohba's conjecture (Noel–Reed–Wu).** A `k`-colourable graph on at most `2k+1` vertices is
`k`-choosable, for lists over any colour type. -/
theorem ohba [Fintype V] {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k)
    (hV : Fintype.card V ≤ 2 * k + 1) (C : Type*) : ChoosableWith G C k := by
  sorry

/-- `ch(G) = χ(G)` for `|V(G)| ≤ 2χ(G)+1`: `G` is `χ(G)`-choosable over every colour type, and
no `k < χ(G)` works. -/
theorem ohba_chromatic_choosable [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 2 * G.chromaticNumber.toNat + 1) :
    (∀ C : Type*, ChoosableWith G C G.chromaticNumber.toNat) ∧
      ∀ k, ChoosableWith G (Fin k) k → G.chromaticNumber.toNat ≤ k := by
  sorry

end Main

section Sanity

open LeanPool.K5MinorFreeChoosability

/-- `K_{3,3}` is not 2-choosable. -/
theorem K33_not_two_choosable :
    ¬ ChoosableWith (completeBipartiteGraph (Fin 3) (Fin 3)) ℕ 2 := by
  sorry

/-- The complete `k`-partite graph with parts of size two (cocktail party graph). -/
def cocktailParty (k : ℕ) : SimpleGraph (Fin k × Fin 2) := (⊤ : SimpleGraph (Fin k)).comap Prod.fst

/-- **Erdős–Rubin–Taylor.** `K_{2,…,2}` with `k` parts is `k`-choosable. -/
theorem cocktailParty_choosable (k : ℕ) (C : Type*) : ChoosableWith (cocktailParty k) C k := by
  sorry

/-- `K_{2,2,2}` is 3-choosable. -/
theorem K222_three_choosable : ChoosableWith (cocktailParty 3) ℕ 3 := by
  sorry

end Sanity

end OhbaNRW
