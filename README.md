# Ohba's conjecture (Noel–Reed–Wu) in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

Source: J. A. Noel, B. A. Reed, H. Wu, *A proof of a conjecture of Ohba*, J. Graph Theory 79(1)
(2015) 86–102, [doi:10.1002/jgt.21819](https://doi.org/10.1002/jgt.21819), arXiv:1211.1999 (the formalization follows arXiv version 2). The formalization is by a
different author; the paper's authors were not involved.

**Theorem (Ohba's conjecture).** If `G` is a finite graph with `|V(G)| ≤ 2χ(G) + 1`, then
`ch(G) = χ(G)`.

The audited statements are in [`OhbaChallenge.lean`](OhbaChallenge.lean), which imports only
Mathlib:

```lean
theorem ohba [Fintype V] {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k)
    (hV : Fintype.card V ≤ 2 * k + 1) (C : Type*) : ChoosableWith G C k

theorem ohba_chromatic_choosable [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 2 * G.chromaticNumber.toNat + 1) :
    (∀ C : Type*, ChoosableWith G C G.chromaticNumber.toNat) ∧
      ∀ k, ChoosableWith G (Fin k) k → G.chromaticNumber.toNat ≤ k
```

`ChoosableWith G C k`: every assignment of lists `L v : Finset C` with at least `k` colours
admits a proper colouring `G.Coloring C` choosing from the lists (`ListColourable`).

## Compared statements (`comparator.json`, namespace `OhbaNRW`)

| Paper | Lean |
|---|---|
| Main theorem (`k`-colourable, `≤ 2k+1` vertices ⇒ `k`-choosable) | `ohba` |
| Main theorem (`ch(G) = χ(G)`) | `ohba_chromatic_choosable` |
| §1.1, complete multipartite form | `ohba_core` |
| Sharpness: `K_{3,3}` is not 2-choosable | `K33_not_two_choosable` |
| Erdős–Rubin–Taylor: `K_{2,…,2}` is `k`-choosable; `K_{2,2,2}` is 3-choosable | `cocktailParty_choosable`, `K222_three_choosable` |

## Layout

| Module | Content |
|---|---|
| `OhbaChallenge` | Definitions (verbatim) and the six statements with `sorry` (Mathlib only). |
| `OhbaSolution` | Imports the library, where the six statements are proved. |
| `OhbaNRW/Basic` | Encoding of complete multipartite graphs (`p : V → ℕ`, `S : Finset V`), Hall, reductions. |
| `OhbaNRW/MinCex` | §1.1: minimal counterexample, Lemma 1.5, Prop. 1.7, Cor. 1.8–1.12. |
| `OhbaNRW/Claim24`, `NearAcceptable` | §2: Claim 2.4, Prop. 1.13 (strong form), Lemma 2.3. |
| `OhbaNRW/Construct` | §3: Lemma 3.1 (near-acceptable colourings from `k` frequent colours). |
| `OhbaNRW/Counting`, `Singletons`, `Lemma46`, `Prop49`, `Arith`, `Final` | §4: maximal lists, Lemma 4.1, Prop. 4.3, Cor. 4.5, Lemma 4.6, Cor. 4.7/4.8, (4.2), Prop. 4.9, 4.12, 4.13. |
| `OhbaNRW/Step`, `Main`, `Sanity` | Assembly, main theorems, sanity checks. |

`BLUEPRINT.md` describes the decomposition and lists the gaps of the paper found during the
formalization, with the repairs used. None of them changes a statement of the paper:

1. Proposition 1.13 is used in the stronger form given by its proof (needed to keep
   near-acceptability).
2. Claim 2.4 uses that the colouring is acceptable on multi-vertex colour classes; this is an
   explicit hypothesis.
3. Lemma 4.6: frequency under the modified lists `L''` is measured against
   `|V| - |C(L'')|`; Proposition 4.3, applied to `L''`, closes the step the paper calls clear.

`checks/*.lean.txt` are the axiom and `pp.all` comparison scripts (rename to `.lean` to run).

## Dependency (lake `require`, pinned; no code copied)

* [planar-list-colouring](https://github.com/jtraverso/planar-list-colouring) @ `5b26212`
  (PALOMAR-2026-10-15-000005 v2): the definitions `ListColourable` and `ChoosableWith` in
  `LeanPool.K5MinorFreeChoosability.Basic`.

## Building

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```
lake exe cache get
lake build
```

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
