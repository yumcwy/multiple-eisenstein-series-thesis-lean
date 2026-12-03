# Mathematical coverage

The [source index](statements.md) records the edition used for comparisons. The correspondence below specifies the mathematical content of the Lean results. Numbered items outside this table are pending in Lean. A single thesis theorem may contain several different claims.

| Thesis location | Lean proof or definition | Scope |
|---|---|---|
| Chapter 1, definition of MZVs and proposition on their algebra homomorphisms | [MultipleZeta](../Thesis/MultipleZeta.lean), [Convergence](../Thesis/Convergence.lean) | Inclusive truncations, general admissible convergence and the finite and infinite harmonic products for all positive indices in their stated domains. The iterated-integral representation and integral shuffle are pending. |
| Chapter 1, raw MES and their lattice order | [Eisenstein](../Thesis/Eisenstein.lean) | `cutoff`, `HasMES`, uniqueness, the empty index, and the harmonic product at each finite rectangle. The horizontal limit precedes the height limit. General existence of these limits is pending. |
| Lemma 2.11 | [Tableaux](../Thesis/Tableaux.lean) | Mutually inverse maps between packed semistandard tableaux and strict horizontal-strip chains. The packing hypothesis and the one-cell witness are explicit. |
| Chapter 2, quasi-shuffle and convolution | [Tableaux](../Thesis/Tableaux.lean), [Convolution](../Thesis/Tableaux/Convolution.lean) | Full merge of letters. Weighted sums over a finite skew shape cut at any finite list of ordered intervals, with arbitrary commutative semiring weights. The quotient Hopf isomorphism and full Jacobi–Trudi theorem are pending. |
| Chapter 3, central factorial numbers and integral spans | [Schur](../Thesis/Schur.lean) | The two polynomial change-of-basis recursions and the coefficientwise saturation criterion. The Schur transition theorem and the width-three basis theorem are pending as whole statements. |
| Chapter 3, subdiagram and integral lattice tables | [Exact finite computation](../scripts/check_schur_tables.py) | Both directions of subdiagram support through size 14 and truncated integral lattices through weight 16. The integral spanning conjecture remains a conjecture. |
| Chapter 4, single-index rows and applications | [Analytic](../Thesis/Analytic.lean) | Binomial rows in all even weights under the admissibility bounds, the odd-minimum coefficient formula and exact weight-eight identities. The analytic modularity criterion and Hecke converse theorem are pending. |
| Chapter 4, three-cell sign arguments | [SkewSign](../Thesis/Analytic/SkewSign.lean) | Three strict inequalities for actual real multiple zeta values, including the exceptional row with labels 3, 4, 5. |
| Chapters 1 and 5, prime detectors | [Primes](../Thesis/Primes.lean) | Sign and vanishing of the two divisor-sum detectors, prime characterization, polynomial identities for Schur expansions and the elementary second-moment inequality. The asymptotic singular-series and density theorems are pending. |

Conjectures and open questions are recorded with those designations in the source index. They are not assumed as axioms in the Lean proofs.
