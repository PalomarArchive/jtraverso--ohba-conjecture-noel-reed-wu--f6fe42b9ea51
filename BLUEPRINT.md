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

* L3.1 `MinCex.exists_nearAcc_of_frequent`: `≥ k` frequent colours ⇒ a near-acceptable
  colouring exists (hence, with L2.3, `MinCex.card_frequent_lt`: fewer than `k` frequent
  colours). Formalisation:
  * `F` = `k` frequent colours. Phase 1 (`Ph1`): an acceptable partial colouring of `V1` by
    colours outside `F`, maximising `|V1|·(k+1) + #parts(V1)` (lexicographic order).
    `Ph1.improve` is the recolouring move behind (i)/(ii): a colour `c ∉ F` available on
    `W ⊆` part `q` (uncoloured) is used at least `|W|` times on `V1` outside `q`.
  * Claim 3.2 (`hclaim`) as in the paper (if `|V1| ≥ k+1`, phase 3 finishes at once).
  * Phase 2, **reformulated**: instead of the ordered greedy procedure we take a set `I` of
    parts whose residues `R_P = P - V1` have size `≥ 2`, coloured part-wise by distinct
    colours of `F` available on the whole residue, maximising `Σ_{P∈I} |R_P|`. Two exchange
    arguments replace the ordering: (adding a part) every unused colour of `F` misses some
    vertex of the residue of the stuck part `q` (an outside part with the largest residue), and
    (swapping) so does the colour of every part of `I` with a smaller residue than `q`.
    Counting via (i)/(ii) (`hF1`–`hF45`, as in (3.1)/(3.2)) then forces `I = ∅`, `|V1| = k`,
    `V1 ∩ q = ∅`, `|q| ≥ 3`, and a colour of `F` available on two vertices of `q`.
  * Phase 3 (`nearAcc_of_phases`): the rest goes injectively into the unused colours of `F`.

## 5. Adding colours to lists, §4 (files `Counting`, `Singletons`, `Lemma46`, `Prop49`,
`Arith`, `Final`)

* Maximal `L` (adding any colour of `Cols` to any list makes it colourable): exists by
  finiteness (`MinCex.exists_maximal`).
* L4.1 `frequent_mem_singleton`. P4.3 `card_cols_sub_le_singletons` (does **not** use
  maximality). C4.5 `frequent_of_forall_singleton`.
* L4.6 `card_freq_add_lt`: `#frequent + #singletons < k`, i.e. fewer than `b` frequent colours.
  Distinct representatives `c_v ∈ L(v) - A_b` by the easy Hall lemma; the colouring for `L` is
  built from the one for `L''` exactly as in the paper.
* C4.7 + C4.8 `three_mul_le`: `3b + (k-b) ≤ 2k+1`.
* (4.2) `arith_42`: `2θ ≤ s` (`s = k - b` singletons), from the double count of (4.1)
  restricted to globally frequent colours.
* P4.9 `prop49` via `exists_deficient` (maximum-deficiency Hall violator + Claim 2.4, the
  argument of L2.3 isolated as a lemma).
* `c*` non-frequent maximising `|N(c*)|`, `n = |N(c*)| ≤ k`, `γ = k - n`.
* P4.13 `arith_413` in the weak form `γ ≤ k+1-b-2θ` (the paper proves `γ < (k+1-b-2θ)/2`).
* P4.12 / final contradiction `arith_412`: **simplified**: instead of `Z` (the `b-1` colours most
  common on `X`) and `Y = N(X) - Z` we use the set `F` of frequent colours itself
  (`|F| ≤ b-1`, `F ⊆ N(X)` by L4.1). If every non-frequent colour were available for at most
  `θ-1` vertices of `X`, double counting `Σ_{v∈X} |L(v) - F|` gives
  `|X|(k-|F|) ≤ (|N(X)| - |F|)(θ-1)`, impossible with `|X| ≥ s+1-θ`, `|N(X)| ≤ 2k - n` and
  `γ ≤ k+1-b-2θ`. A non-frequent colour available for `≥ θ` singletons is frequent:
  contradiction.

## 6. Sanity checks (file `OhbaNRW/Sanity.lean`)

* `K_{3,3}` is not 2-choosable (lists `{1,2},{1,3},{2,3}` on both sides): `6 > 2·2+1`.
* `K_{2,2,2}` is 3-choosable: a corollary of the main theorem (`6 ≤ 2·3+1`).

## Status (2026-12-12, closed)

Compiled module by module (direct `lean` per module; never `lake build`). `checks/Axioms.lean.txt`:
every listed theorem, in particular `OhbaNRW.ohba` and `OhbaNRW.ohba_chromatic_choosable`,
depends only on `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no axioms, no
`native_decide` in the project.

## Notes on the paper (gaps and minimal repairs)

1. **Proposition 1.13.** As stated (surjectivity only) it does not preserve
   near-acceptability; its proof gives more, and we state that: every vertex is acceptable
   under `g` or keeps its `f`-colour with its `g`-class inside its `f`-class
   (`MinCex.exists_surjective`). This is what L2.3 and P4.9 use.
2. **Claim 2.4** uses implicitly that `f` is acceptable on classes with more than one vertex;
   it is an explicit hypothesis (`hfa`) of `MinCex.false_of_claim24`, satisfied in both uses.
3. **Lemma 4.6.** "Clearly there are at least `k` frequent colours under `L''`": frequency
   among singletons is measured against `θ'' = |V| - |C(L'')|`, which may differ from `θ`. Repair:
   assume `G` is not `L''`-colourable; then `L''` is again a minimal counterexample, and
   Proposition 4.3 (which does not use maximality) applied to `L''` gives `θ'' ≤ #singletons`,
   so each colour of `A_k` is frequent under `L''`; Lemmas 2.3 + 3.1 for `L''` then give the
   contradiction. The statement is unchanged.
4. **Lemma 3.1, phase 2** is formalised by an extremal choice instead of the ordered greedy
   procedure (§4 above); the conclusion is the same.
5. **§4.1**: the set `Z` is replaced by the set of frequent colours, and Proposition 4.13 is
   used in a weaker form; both are simplifications, not repairs.
