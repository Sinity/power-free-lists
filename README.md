# Power-free words from lists

**This repository has moved to [words-from-lists](https://github.com/Sinity/words-from-lists), folder [`papers/power-free`](https://github.com/Sinity/words-from-lists/tree/main/papers/power-free), with its history.** New versions of the paper and of the Lean proofs appear only there. This repository stays readable but is no longer maintained.

[Paper (PDF)](paper/power-free-lists.pdf) · [Statements and definitions with proofs: `Check.lean`](Check.lean) · [Statements only: `Challenge.lean`](Challenge.lean) · [Hexagon 2612.06314](https://hexagonmath.org/2612.06314) · [Diderot](https://projectdiderot.com/papers/64e90094-e10e-4dbc-b703-944ffbe1541b)

A word is *cube-free* if no block stands three times in a row: `0010011` is cube-free, `01000` is not. Suppose that at every step someone offers a list of *q* letters, which may depend on everything written so far, and the next letter must come from the list. Which lists leave the fewest cube-free words?

**Theorem.** For *q* ≥ 3 it is the list that never changes. The same holds for every exponent above 2 in place of cubes, so also for overlap-free words and for all higher powers.

One step for cubes and *q* = 3, after `00`:

| offered | can follow | why |
|---|---|---|
| `0`, `1`, `2` | `1`, `2` | `000` is a cube |
| `1`, `2`, `3` | `1`, `2`, `3` | the new letter `3` helps at once |

A new letter helps at once, but it also hides part of the history from later letters. The proof shows that the help is always worth more. Below exponent 2 this is no longer true: Section 12 of the paper has counterexamples.

The *exponent* of a word is its length divided by a period, so squares have exponent 2 and cubes 3. The paper proves the theorem for all exponents above 2 if *q* ≥ 3, and for all exponents above 3 if *q* = 2. Lean has checked all of this. The written proof uses a computer check for *q* = 3 and exponents between 2 and 3, and for *q* = 2 and exponents between 3 and 4. For *q* = 3 the Lean proof is a different one and needs none. For *q* = 2 it has the same plan as the written proof, and Lean's kernel itself makes its comparisons, with other numbers.

## What Lean checks

[`Check.lean`](Check.lean) states every definition from scratch, using only Mathlib. Reading that one file is enough to know what has been proved.

| Lean name | Statement |
|---|---|
| `Check.power_free`, `Check.cube_free` | *k*-th powers with *k* ≥ 3, and cubes, for *q* ≥ 3; *k*-th powers with *k* ≥ 4 for *q* = 2 |
| `Check.power_free_below` | the same after a given word |
| `Check.overlap_free` | overlap-free words; *q* ≥ 3 |
| `Check.exponent_free` | no factor of exponent ≥ β: all β > 2 for *q* ≥ 3, all β > 3 for *q* = 2 |
| `Check.exponent_plus_free` | no factor of exponent > β: all β ≥ 2 for *q* ≥ 3, all β ≥ 3 for *q* = 2 |
| `Check.match_sequences`, `Check.match_sequences_three` | Theorem 1 of the paper, for general forbidden repetitions |
| `Check.below`, `Check.fixed_lists` | Theorem 1 after a given word, and for one list at each position |
| `Check.constant` | offering the same letters every time gives equality |

[`CheckMore.lean`](CheckMore.lean) has further results, with the same definitions:

| Lean name | Statement |
|---|---|
| `Check.fixed_lists_eq` | one list for each position: in the cases of Theorem 1 only equal lists leave the fewest words, from the first length at which a word is excluded |
| `Check.power_free_eq` | the same for *k*-th powers: *k* ≥ 3 for *q* ≥ 3, *k* ≥ 4 for *q* = 2 |
| `Check.exponent_free_eq`, `Check.exponent_plus_free_eq` | the same for all exponents β in the ranges of `Check.exponent_free` and `Check.exponent_plus_free` |
| `Check.growth`, `Check.growth_nil` | a lower bound for the growth of the number of words, for any lists |
| `Check.long_words` | words of every length without exponents above 1 + 1/*t* from lists of *q* ≥ *t* + 2√*t* letters |
| `Check.five_thirds`, `Check.eight_fifths`, `Check.eight_fifths_plus`, `Check.three_halves_plus` | below exponent 2, *q* = 3 and length 8: some lists leave 24 words, a constant list 30 |
| `Check.three_halves`, `Check.seven_fifths_plus` | *q* = 4 and length 9: 192 against 216 |
| `Check.three_halves_five`, `Check.seven_fifths_plus_five`, `Check.four_thirds_plus_five`, `Check.five_fourths_plus_five`, `Check.four_thirds_five` | *q* = 5 and lengths 9 to 11: again fewer words than a constant list leaves |

[`CheckRandom.lean`](CheckRandom.lean) has Theorem 4. Random letters are given, and no letter ever has conditional probability above 1/*q*, whatever was written before:

| Lean name | Statement |
|---|---|
| `Check.random_letters` | the general step, for any property of words: if at least *T* paths have it in every tree with *q* letters after each word, the random word has it with probability at least *T*/*qⁿ* |
| `Check.random_match_sequences`, `Check.random_power_free`, `Check.random_exponent_free`, `Check.random_exponent_plus_free` | the random word is good at least with the probability for independent uniform letters, in all cases of Theorems 1 and 2 |
| `Check.random_match_sequences_eq`, `Check.random_power_free_eq`, `Check.random_exponent_free_eq`, `Check.random_exponent_plus_free_eq` | for independent letters there is equality only if they are uniform on one set of *q* letters, from the first length at which a word is excluded |

[`CheckLimits.lean`](CheckLimits.lean) has results of Section 11:

| Lean name | Statement |
|---|---|
| `Check.infinite_word` | an infinite word without exponents above 1 + 1/*t* from lists of *q* ≥ *t* + 2√*t* letters |
| `Check.threshold` | an infinite word in which all exponents are smaller than 1 + 1/(√*q* − 1)², from lists of *q* ≥ 2 letters: the upper bound for the list repetition threshold |
| `Check.growth_rate`, `Check.growth_rate_plus` | the growth rate exists, and the least numbers of words that lists can leave have the same one; exponents as in `Check.exponent_free` and `Check.exponent_plus_free` |
| `Check.circular_square_free`, `Check.circular_exponent_free`, `Check.circular_exponent_plus_free` | Theorem 6, with one list for each place on the circle: at least the share 0.32 of the square-free words is square-free on the circle if *q* ≥ 5; for other exponents the shares are 0.7 (*q* ≥ 4, overlaps and exponents above 2) and 0.52 (*q* ≥ 3, exponents from 3 on) |

**Not in Lean:** the lower bound for the list repetition threshold, which rests on the known values for one alphabet; Shur's formulas and numbers for the growth rates; the entries *q* = 6 and *q* = 20 of Table 7; the example with 360 and 408 at the end of Section 11; Lemma 19; and the counterexamples for *q* = 5 and lengths 13 and 14, which rest on two programs.

The proof is in [`PowerFree/`](PowerFree/), about 14,400 lines; [`PowerFree.lean`](PowerFree.lean) lists which lemma of the paper is which Lean theorem. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`. `Challenge.lean` has the statements of these four files, without proofs. General facts about words and trees are in [`LargeLists/`](LargeLists/), about 550 lines copied from [Square-free words from large lists](https://github.com/Sinity/square-free-large-lists), which treats squares. Version 4 of that paper, which this one cites, is available as a [PDF on GitHub](https://github.com/Sinity/square-free-large-lists/blob/44e2f4e/paper/square-free-large-lists.pdf) and on [Diderot](https://projectdiderot.com/papers/ae825a03-7771-4c7f-b8ea-3f9a6f9efdac); its Hexagon number is [2612.06026](https://hexagonmath.org/2612.06026).

```sh
lake exe cache get
lake build                                 # prints the axiom reports
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json   # Challenge.lean against the proofs
```

We built version 5, which has the same Lean files as version 6, in an empty build directory, on our own machine. Only the three standard axioms occur. Comparator, NanoDa and con-ron accepted all 24 theorems that `comparator.json` listed in version 4; they were not run on the later theorems. Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module.

## Scripts

No step of the Lean proof uses these. The Python files need only Python 3; the others need a C++ compiler.

`scripts/three_letters.cc` is part of the written proof in Section 8, but not of the Lean proof. It compares fee and gap in all cases left there, in integer arithmetic, prints Table 4, and ends with exit code 0 only if every fee is smaller than its gap. It takes between two and three minutes:

```sh
g++ -O2 -std=c++17 -o three_letters scripts/three_letters.cc && ./three_letters
```

The folder [`two_letters/`](two_letters/) belongs to the written proof in Section 9, but not to the Lean proof. `table.py` compares fee and gap in exact fractions and prints Table 5 (`table.out` is its output, 11 seconds). `test_table.py` compares its bounds with exact counts, and `payers.py` tests the rule for the payers:

```sh
cd two_letters
python3 table.py
g++ -O2 -o exactF exactF.cc && python3 test_table.py 20
python3 payers.py
```

The others are checks and searches:

- `scripts/constants.py`, `scripts/short_lists.py`: all numerical comparisons of the paper in exact fractions; the second also checks the words of Section 7.
- `scripts/structure.py`, `scripts/numeric.py`: tests of the lemmas on random and on short words (`runs.py` has the shared functions).
- `scripts/beyond.cc`, `scripts/beyondcap.cc`, `scripts/slow.cc`: the counts in the table of counterexamples. `slow.cc` shares no code with the other two.
- `scripts/ties.cc`, `scripts/stretch.py`: exact small cases for Section 10. `python3 stretch.py below4` takes exponents between 3 and 4 for *q* = 2.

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

## Related projects

- [Square-free words from adaptive lists](https://github.com/Sinity/square-free-lists): lists of three letters, and colourings of cycles without repetitions.
- [Square-free words from large lists](https://github.com/Sinity/square-free-large-lists): lists of four or more letters.

## Contributions

Sinity directed the project. Claude Opus 5.6 agents (Anthropic) found the arguments for the main range, formalized them and wrote the paper. The idea for two letters came from a run of Gemini 4 Neon (Google); Claude agents worked out the proof. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
