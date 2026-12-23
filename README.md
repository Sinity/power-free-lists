# Power-free words from lists

[Paper (PDF)](paper/power-free-lists.pdf) · [Statements and definitions with proofs: `Check.lean`](Check.lean) · [Statements only: `Challenge.lean`](Challenge.lean) · [Hexagon 2612.06314](https://hexagonmath.org/2612.06314) · [Diderot](https://projectdiderot.com/papers/dcb4589a-f282-429e-89c5-989ea96a2453)

A word is *cube-free* if no block stands three times in a row: `0010011` is cube-free, `01000` is not. Suppose that at every step someone offers a list of *q* letters, which may depend on everything written so far, and the next letter must come from the list. Which lists leave the fewest cube-free words?

**Theorem.** For *q* ≥ 3 it is the list that never changes. The same holds for every exponent above 2 in place of cubes, so also for overlap-free words and for all higher powers.

One step for cubes and *q* = 3, after `00`:

| offered | can follow | why |
|---|---|---|
| `0`, `1`, `2` | `1`, `2` | `000` is a cube |
| `1`, `2`, `3` | `1`, `2`, `3` | the new letter `3` helps at once |

A new letter helps at once, but it also hides part of the history from later letters. The proof shows that the help is always worth more. Below exponent 2 this is no longer true: Section 11 of the paper has counterexamples.

The *exponent* of a word is its length divided by a period, so squares have exponent 2 and cubes 3. The paper proves the theorem for all exponents above 2 if *q* ≥ 3, and from 4 on also if *q* = 2. Lean has checked the part listed below. For *q* = 3 and exponents between 2 and 3 the proof uses a computer check; the other parts outside Lean are proved by hand.

## What Lean checks

[`Check.lean`](Check.lean) states every definition from scratch, using only Mathlib. Reading that one file is enough to know what has been proved.

| Lean name | Statement |
|---|---|
| `Check.power_free`, `Check.cube_free` | *k*-th powers with *k* ≥ 3, and cubes; *q* ≥ 3 |
| `Check.power_free_below` | the same after a given word |
| `Check.overlap_free` | overlap-free words; *q* ≥ 4 |
| `Check.exponent_large`, `Check.exponent_plus_large` | no factor of exponent ≥ β (2 < β < 26/9), or > β (2 ≤ β < 26/9); *q* ≥ 4 |
| `Check.exponent_three`, `Check.exponent_plus_three` | the same for 3 < β < 31/8 and 3 ≤ β < 31/8; *q* = 3 |
| `Check.match_sequences`, `Check.match_sequences_three` | Theorem 1 of the paper, for general forbidden repetitions |
| `Check.below`, `Check.fixed_lists` | Theorem 1 after a given word, and for one list at each position |
| `Check.constant` | offering the same letters every time gives equality |

**Not in Lean:** the exponents just below an integer from 3 on, and lists of two letters (Section 7; both hand proofs); three letters with exponents between 2 and 3 (Section 8, a proof with a computer check); the short step from Theorem 1 to other exponents, such as 7/2 for *q* = 4, the theorem that only constant lists attain the minimum among lists fixed in advance, the consequences in Section 10, and the counterexamples in Section 11.

The proof is in [`PowerFree/`](PowerFree/), about 3,600 lines; [`PowerFree.lean`](PowerFree.lean) lists which lemma of the paper is which Lean theorem. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`. Comparator has confirmed that it proves the statements in `Challenge.lean`, and three kernels accept it: Lean's own, nanoda and con-ron. General facts about words and trees are in [`LargeLists/`](LargeLists/), about 550 lines copied from [Square-free words from large lists](https://github.com/Sinity/square-free-large-lists), which treats squares.

```sh
lake exe cache get
lake build                                 # prints the axiom report from Check.lean
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json   # Challenge.lean against Check.lean
```

We ran the build and Comparator on a fresh clone of this repository. Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module.

## Scripts

No step of the Lean proof uses these. The Python files need only Python 3; the others need a C++ compiler.

`scripts/three_letters.cc` is part of the written proof in Section 8. It compares fee and gap in all cases left there, in integer arithmetic, prints Table 4, and ends with exit code 0 only if every fee is smaller than its gap. It takes between two and three minutes:

```sh
g++ -O2 -std=c++17 -o three_letters scripts/three_letters.cc && ./three_letters
```

The others are checks and searches:

- `scripts/constants.py`, `scripts/short_lists.py`: all numerical comparisons of the paper in exact fractions; the second also checks the words of Section 7.
- `scripts/structure.py`, `scripts/numeric.py`: tests of the lemmas on random and on short words (`runs.py` has the shared functions).
- `scripts/beyond.cc`, `scripts/beyondcap.cc`, `scripts/slow.cc`: the counts in the table of counterexamples. `slow.cc` shares no code with the other two.

`numeric.py` takes the number of a case, 0 to 5, and `structure.py` a random seed and a time limit in seconds. The C++ programs take a class, *q* and *n*. This finds the smallest counterexample, exponent 5/3 with *q* = 3 and *n* = 8, in both ways:

```sh
python3 scripts/numeric.py 0
python3 scripts/structure.py 1 60
g++ -O2 -std=c++17 -o slow scripts/slow.cc && ./slow 5/3 3 8
g++ -O2 -std=c++17 -o beyond scripts/beyond.cc && ./beyond r5/3 3 8
```

## Building the paper

```sh
cd paper
pdflatex power-free-lists.tex
pdflatex power-free-lists.tex   # again, for the page references
```

It needs TeX Live with the newpx and Source Sans Pro fonts. The style file `sinity-paper.sty` is included.

## Contributions

Sinity directed the project. Claude Opus 5.6 agents (Anthropic) found the arguments for the main range, formalized them and wrote the paper. The idea for two letters came from a run of Gemini 4 Neon (Google); Claude agents worked out the proof. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
