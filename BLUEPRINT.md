# Blueprint: Ohba's conjecture (Noel–Reed–Wu)

J. A. Noel, B. A. Reed, H. Wu, *A proof of a conjecture of Ohba*, J. Graph Theory 79 (2015),
arXiv:1211.1999 (v2 used). **Theorem.** If `|V(G)| ≤ 2χ(G)+1` then `ch(G) = χ(G)`.

Local, unpublished development. Reused registered definitions (lake `require`, never copied):
`LeanPool.K5MinorFreeChoosability.ListColourable` and `ChoosableWith` from
`jtraverso/planar-list-colouring @ 5b26212` (PALOMAR-2026-10-15-000005 v2), module
`LeanPool.K5MinorFreeChoosability.Basic` (imports only Mathlib). Hall's theorem: Mathlib
`Finset.all_card_le_biUnion_card_iff_exists_injective`.

Note on the task description: the NRW proof does **not** reduce to parts of size `≤ 3` (that
is the earlier route of Ohba / Kierstead / Shen–He–Zheng–Li for small independence number).
NRW work with an arbitrary complete `k`-partite minimal counterexample; part sizes only enter
through Lemma 1.5 / Cor. 4.7 (no part of size 2) and Cor. 4.8 (`b ≤ (k+1)/2`).

## 0. Encoding

* Ambient vertex type `V`, colour type `C`, part map `p : V → ℕ`; the graph is the complete
  multipartite graph `u ~ v ↔ p u ≠ p v` restricted to a vertex set `S : Finset V`.
* `numParts p S = #(S.image p)` (the chromatic number of the induced complete multipartite
  graph).
* `IsAcceptable p S L f`: `f v ∈ L v` on `S`, and `p u ≠ p v → f u ≠ f v` on `S`.
* `OhbaBelow p n`: Ohba's statement (`≤ k` parts, `≤ 2k+1` vertices, lists `≥ k`) for every
  vertex set of size `< n` — the minimality hypothesis.
* Graph statement: `G.Colorable k → card V ≤ 2k+1 → ChoosableWith G C k` (for every colour
  type `C`). With `k = χ(G)` this is `ch(G) ≤ χ(G)`; `χ ≤ ch` is classical.

## 1. Reductions (file `OhbaNRW/Basic.lean`, `OhbaNRW/Main.lean`)

* R1 `colourable_mono_parts`: if `q` refines `p` (`p u ≠ p v → q u ≠ q v`) then
  `Colourable q S L → Colourable p S L` (adding edges between classes).
* R2 `exists_refine_numParts_eq`: if `numParts p S ≤ k ≤ #S` there is a refinement `q` with
  exactly `k` parts on `S` (split a class with two vertices, repeat).
* R3 `colourable_of_card_le_lists` (Hall): if `#S ≤ #(L v)` on `S`, an injective list
  colouring exists (so the case `#S < k` is trivial).
* R4 `ohba_core`: strong induction on `#S`; after R2/R3 it remains `colourable_of_exact`:
  exactly `k` parts, `#S ≤ 2k+1`, lists `≥ k`, induction hypothesis `OhbaBelow p #S`.
* R5 `ohba`: from a `k`-colouring `c` of `G` take `p = c`; `G` is a subgraph of the
  complete multipartite graph, so an acceptable colouring is a proper list colouring.

## 2. Minimal counterexample, §1.1 (file `OhbaNRW/MinCex.lean`)

Context `MinCex p S L k`: exactly `k` parts, `#S ≤ 2k+1`, lists `≥ k`, not colourable,
`OhbaBelow p #S`. `Cols = S.biUnion L`, `N(c) = {v ∈ S | c ∈ L v}`.

* (1.1–1.3) `MinCex.false_of_partial`: no nonempty `A ⊆ S`, acceptable `g` on `A`, `κ` with
  `#(S\A) ≤ 2(k-κ)+1`, `numParts p (S\A) ≤ k-κ`, `#(L v \ g(A)) ≥ k-κ` on `S\A`.
* L1.5 `MinCex.no_common_colour`: a part with `≥ 2` vertices has no common colour
  (`A` = the part, `g` constant, `κ = 1`).
* P1.7 / C1.8 `MinCex.exists_colour_injection`: injective `h : Cols → S` with
  `c ∈ L (h c)` (Hall on colours; minimal Hall violator `T`, match `T - c`, `κ = 0`).
* C1.9 `MinCex.card_cols_lt`: `#Cols < #S`.
* C1.10 `MinCex.disjoint_lists`: disjoint lists ⇒ their union is `Cols` and `#Cols = 2k`.
* C1.12 `MinCex.card_eq`: `#S = 2k+1` (part of size 2 ⇒ C1.10; else a singleton; `k ≤ 1`
  trivial).
* P1.13 `MinCex.exists_surjective`: from a proper `f : S → Cols`, a proper surjective `g`
  with each vertex either acceptable or with `g`-class inside its `f`-class (maximise the
  number of colours at which `g` agrees with `h`).

## 3. Near-acceptable colourings, §2 (file `OhbaNRW/NearAcceptable.lean`)

* `θ = #S - #Cols > 0`. Frequent colour: in `≥ k+1` lists (globally frequent) or in the lists
  of `≥ θ` singletons.
* Near-acceptable `f`: proper, and each `v` has `f v ∈ L v` or (`f v` frequent and `v` alone in
  its class).
* `B_f`: bipartite graph colour classes × colours, class `X` joined to `⋂_{v∈X} L v`.
* C2.4 (core Hall step): `f` surjective onto `Cols`, `S_f` a set of classes with
  `Vf - S_f` matchable avoiding `N(S_f)` (2.2), and `≥ θ` singleton classes outside `S_f`
  (2.3) ⇒ contradiction (partial colouring with `κ` = number of non-singleton classes).
* L2.3: near-acceptable ⇒ acceptable (two cases: globally frequent — counting `|S| ≤ k`;
  frequent among singletons — maximal-deficiency Hall violator + P1.13 + C2.4).

## 4. Constructing near-acceptable colourings, §3 (file `OhbaNRW/Construct.lean`)

* L3.1: `≥ k` frequent colours ⇒ near-acceptable colouring exists. Three-phase greedy:
  phase 1 maximal acceptable partial colouring by non-`F` colours (max vertices, then max
  parts); Claim 3.2 (every 2-part meets `V1`); phase 2 colour remaining part-residues by
  unused frequent colours in increasing residue order; phase 3 injective into unused `F`.
  Counting (3.1), (3.2) forces `i = 0`, `|V1| = k`, and a colour of `F` shared by two
  vertices of `P1`.

## 5. Adding colours to lists, §4 (file `OhbaNRW/Counting.lean`)

* Maximal `L` (adding any colour of `Cols` to any list makes it colourable): exists by
  finiteness (maximise `Σ #(L v)` over bad `L' ≥ L` with `L' v ⊆ Cols`).
* L4.1 frequent ⇒ in every singleton's list. P4.3: `≥ θ` singletons (double count
  `Σ |N(c)|`, inequality (4.1)). C4.4 `θ + b ≤ k`. C4.5 frequent ⇔ in all singleton lists.
* L4.6 fewer than `b` frequent colours (replace singleton lists by a common `k`-set `A_k`).
* C4.7 no part of size 2. C4.8 `b ≤ (k+1)/2`. (4.2) `2θ < k+1-b`.
* P4.9 for a non-frequent colour `c`: singleton set `X` with `|X| ≥ k+1-b-θ` and
  `|⋃_X L| ≤ 2k - |N(c)|` (uses maximality, P1.13, (2.2), C2.4).
* Choose non-frequent `c*` maximising `|N(c*)|`, `Z` = `b-1` most popular colours on `X`
  (containing all frequent ones), `c'` most popular in `Y = N(X) - Z`; `α = k - |N(c*)| ≥ 0`.
* P4.12: `α ≥ 2(k+1-b-2θ)` ⇒ `|N(c') ∩ X| ≥ θ` (so `c'` frequent, contradiction).
* P4.13: `α < (k+1-b-2θ)/2`. Together: contradiction. (Rational arithmetic; clear
  denominators, `nlinarith` on small isolated lemmas.)

## 6. Sanity checks (file `OhbaNRW/Sanity.lean`)

* `K_{3,3}` is not 2-choosable (lists `{1,2},{1,3},{2,3}` on both sides): `6 > 2·2+1`.
* `K_{2,2,2}` is 3-choosable: a corollary of the main theorem (`6 ≤ 2·3+1`).

## Status (2026-12-12)

Compiled module by module (`cc.sh`, global lock; never `lake build`). Axioms checked with
`checks/Axioms.lean` (only `propext`, `Classical.choice`, `Quot.sound`, plus `sorryAx` where
noted).

Proved (sorry-free): R1–R4 (`Basic`), §1.1 (`MinCex`: `false_of_partial`, `no_common_colour`,
`exists_colour_injection`, `card_cols_lt`, `disjoint_lists`, `two_le_k`, `card_eq`), Claim 2.4
(`Claim24`), Prop. 1.13 and Lemma 2.3 (`NearAcceptable`), maximal lists and Lemma 4.1
(`Counting`), `sum_card_nbhd`, `card_nbhd_add_le`; sanity checks (`Sanity`).

Proved modulo Lemma 3.1: `card_frequent_lt`, Prop. 4.3 `card_cols_sub_le_singletons`.

Open (`sorry`, marked TODO):
1. `MinCex.exists_nearAcc_of_frequent` — Lemma 3.1 (`OhbaNRW/Construct.lean`).
2. `MinCex.false_of_maximal` — §4 from Cor. 4.5 to Prop. 4.13 (`OhbaNRW/Final.lean`).

`OhbaNRW.ohba`, `ohba_chromaticNumber`, `ohba_chromatic_choosable`, `cocktailParty_choosable`
depend on these two gaps; `K33_not_two_choosable` is sorry-free.
