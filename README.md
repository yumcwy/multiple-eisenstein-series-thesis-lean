# Multiple Eisenstein Series and Their Schur Generalizations

Lean 4 companion to Jinbo Yu's doctoral thesis. This repository contains a partial formalization of the edition of 3 December 2026. The proofs use the manuscript's increasing index convention and the distinction between raw and normalized Eisenstein series.

The library proves absolute convergence and the harmonic product for multiple zeta values at every admissible index. It also contains proofs about skew tableaux, Schur series, divisor sums and the signs of specific multiple zeta values used in the modularity arguments. The full modularity classification and prime-density theorems remain outstanding.

- [Mathematical coverage and outstanding theorems](docs/coverage.md)
- [Index of the 316 numbered statements, definitions, examples, remarks and questions](docs/statements.md)
- [Lean library entry point](Thesis.lean)
- [Reproducible finite Schur computations](scripts/check_schur_tables.py)

## Build

Install Lean through elan and run the following commands in the repository root. The toolchain file pins Lean 4.36.0 and the Lake manifest pins the revision of each dependency.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The final command inspects the kernel dependencies of the project theorems. Its allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Finite computations

The Chapter 3 script reconstructs both tables using exact arithmetic. It depends on Python 3.9 or later and python-flint. In a virtual environment run

```sh
python -m pip install python-flint==0.6.0
python scripts/check_schur_tables.py
```

The sums over infinitely many terms in the Lean files have separate convergence proofs wherever their values enter the checked sign and harmonic-product theorems.
