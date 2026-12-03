# Multiple Eisenstein Series and Their Schur Generalizations

Lean 4 companion to Jinbo Yu's doctoral thesis. The [verification catalogue](docs/verification.md) locates the author's proofs by printed number. It includes all 95 explicit proof environments and additional derivations in the text. Each row gives the exact source lines, the steps covered in Lean, and the remaining proof obligations. The [source index](docs/statements.md) includes all 316 numbered environments in the edition of 3 December 2026.

## Verify a proof by its thesis number

Install [Lean and elan](https://lean-lang.org/install/). Then open a terminal and run the commands below. The repository pins Lean 4.36.0 and its mathlib revision. The first build downloads the dependencies.

```sh
git clone https://github.com/yumcwy/multiple-eisenstein-series-thesis-lean.git
cd multiple-eisenstein-series-thesis-lean
lake exe cache get
lake build
lake env lean Check.lean
```

Look up the printed number in the [catalogue](docs/verification.md). Its link opens the file to run. For example,

```sh
lake env lean Verification/Chapter01/1.5.lean
lake env lean Verification/Chapter02/2.11.lean
lake env lean Verification/Chapter04/4.34.lean
lake env lean Verification/Chapter05/5.10.lean
```

Proposition 1.5 prints the transcendence theorem with its weight-grading hypothesis. Lemma 2.11 verifies how the ordered blocks of equal entries determine the rank filling and how the original entries recover the tableau. Lemma 4.34 verifies Mellin subtraction for every integer K, using zero for a power absent from the Laurent expansion. Lemma 5.10 checks the uniform error bound for every cutoff and odd modulus. Lean displays the types, including their hypotheses, and the axioms used. In VS Code, open the folder with the Lean extension and use **Go to Definition** on a declaration in the numbered file to read its proof.

A proof written in a later chapter uses the number of its original statement. For example, the argument for Theorem 2.78 appears in Chapter 4, and its entry is [2.78.lean](Verification/Chapter02/2.78.lean). The catalogue follows the argument written in the thesis. Standard library lemmas and cited results can supply its inputs.

| Catalogue status | What happens when you run the file |
|---|---|
| **proved** | Lean checks the listed steps of the written argument through its conclusion. |
| **corrected** | Lean checks the corrected statement specified in the catalogue. |
| **partial** | The file shows the available declarations and exits with an error for the outstanding part of the printed statement. |
| **pending** | The file exits with an error identifying the outstanding proof. |

To check the available steps of the proof of Theorem 2.78, run

```sh
THESIS_VERIFY_PARTS=1 lake env lean Verification/Chapter02/2.78.lean
```

This entry checks the three word-layer terms in the exceptional row with labels (3,4,5). The printed uniform sign does not hold for these labels. The theorem's complete classification still has outstanding steps.

## Verify the whole library

```sh
python3 scripts/verification.py --check
python3 scripts/verification.py --available
lake env lean Check.lean
```

The first command checks every numbered file against the catalogue. The second runs Lean on every available declaration in those files. The last checks the kernel axiom dependencies of all project theorems brought in by [the library](Thesis.lean). It permits `propext`, `Classical.choice` and `Quot.sound`. The project-declaration count includes auxiliary lemmas. The catalogue separately counts the manuscript proofs.

To require a proof of **every indexed manuscript proof**, run `python3 scripts/verification.py --complete`. This currently exits with a nonzero status because some indexed proofs are partial or pending. The [coverage notes](docs/coverage.md) summarize the main mathematical results and open obligations.
