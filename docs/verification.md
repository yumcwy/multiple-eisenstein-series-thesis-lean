# Verification of the manuscript proofs

The 105 entries locate all 95 explicit proofs and 10 additional arguments in the text. 18 proved, 0 corrected, 27 partial, 60 pending.

Each link opens the file named after the printed item. The line ranges identify the author's argument in the chapter files in the [edition index](statements.md). A proof deferred to another chapter retains the number of its original statement. An inline argument uses the number of the item to which it belongs.

**Proved** means the listed declarations establish the argument. **Corrected** verifies the specified repair of the argument. **Partial** identifies the verified steps. **Pending** means that the written proof still needs a Lean implementation. Definitions and cited results can serve as inputs. A check of the conclusion by another route does not establish these proof steps. See the [instructions](../README.md).

## Chapter 1

| Item and verification file | Status | Manuscript proof | Checked scope |
|---|---|---|---|
| [Definition 1.1](../Verification/Chapter01/1.1.lean) | proved | `02_background.tex:24–24` | For both strict and weak MZVs, fix the largest variable and bound the inner sum by a power of the harmonic sum. If the last exponent is one, a positive fixed inner summand bounds the series below by a harmonic tail. The empty index has value one. |
| [Proposition 1.2](../Verification/Chapter01/1.2.lean) | pending | `02_background.tex:48–52` | — |
| [Proposition 1.5](../Verification/Chapter01/1.5.lean) | proved | `02_background.tex:80–82` | Assuming the independent weight grading, each nonzero element of a positive rational weight space is transcendental, including every positive-weight MZV. The grading is an explicit hypothesis. |
| [Proposition 1.11](../Verification/Chapter01/1.11.lean) | partial | `02_background.tex:30–38`, `02_background.tex:159–159` | The harmonic product holds for every pair of convergent indices and at every finite truncation. The integral-shuffle character is outstanding. |
| [Theorem 1.18](../Verification/Chapter01/1.18.lean) | partial | `02_background.tex:268–272` | The calculation uses multiplicativity against an admissible word, the real linear comparison operator, and its injectivity to obtain both polynomial identities. The concrete regularized word maps and their evaluation at zero remain to be connected. |
| [Proposition 1.20](../Verification/Chapter01/1.20.lean) | partial | `02_background.tex:284–286` | A weight projection preserves the span of homogeneous generators. Projecting a lifted numerical relation shows each summand vanishes. Homogeneity of the concrete shuffle regularization remains outstanding. |
| [Proposition 1.21](../Verification/Chapter01/1.21.lean) | partial | `02_background.tex:292–294` | Lift through the surjective motivic word map. The numerical kernel hypothesis and the vanishing of the relation ideal on the motivic lift force the period map to be injective. Surjectivity and transport of the motivic basis follow. The concrete motivic word algebra and the comparison with the cited basis theorem remain to be instantiated. |
| [Lemma 1.40](../Verification/Chapter01/1.40.lean) | proved | `02_background.tex:618–618` | The cited proof differentiates both the cotangent partial-fraction expansion and its Fourier expansion k−1 times, yielding the stated positive-index normalization. |
| [Proposition 1.45](../Verification/Chapter01/1.45.lean) | proved | `02_background.tex:709–709` | The weight-twelve cusp form built from E₄³−E₆² is a scalar multiple of the discriminant. Its first Fourier coefficient determines the scalar 1728. Multiplication by Δ identifies the shifted modular space with the cusp space, including weight twelve. |
| [Proposition 1.46](../Verification/Chapter01/1.46.lean) | proved | `02_background.tex:723–728` | Logarithmic differentiation of the eta product gives the discriminant derivative; collecting the Lambert-series terms by their product gives the divisor sum. The general slash formula has coefficient 6/(πi). |
| [Proposition 1.54](../Verification/Chapter01/1.54.lean) | pending | `02_background.tex:810–810` | — |
| [Corollary 1.58](../Verification/Chapter01/1.58.lean) | proved | `02_background.tex:844–850` | The proof first writes the modular form as a polynomial in E₄ and E₆ and bounds the Cauchy-product coefficients, then uses the completed function and reciprocal Gamma to recover the meromorphic ordinary L-function and all its stated values. |
| [Lemma 1.69](../Verification/Chapter01/1.69.lean) | pending | `02_background.tex:1039–1039` | — |
| [Corollary 1.81](../Verification/Chapter01/1.81.lean) | pending | `02_background.tex:1237–1239` | — |

## Chapter 2

| Item and verification file | Status | Manuscript proof | Checked scope |
|---|---|---|---|
| [Theorem 2.6](../Verification/Chapter02/2.6.lean) | pending | `03_multiple_schur_series.tex:96–108` | — |
| [Theorem 2.7](../Verification/Chapter02/2.7.lean) | pending | `03_multiple_schur_series.tex:115–117` | — |
| [Lemma 2.11](../Verification/Chapter02/2.11.lean) | proved | `03_multiple_schur_series.tex:189–191` | A filling determines its ordered blocks of equal entries. Numbering the blocks gives the rank filling. Assigning the distinct entries in increasing order recovers the original filling. The correspondence holds over any linearly ordered alphabet. |
| [Proposition 2.14](../Verification/Chapter02/2.14.lean) | partial | `03_multiple_schur_series.tex:223–235` | The surjectivity part follows the manuscript by lifting every basis word to its column, whose unique packed filling reads its letters in order. |
| [Proposition 2.15](../Verification/Chapter02/2.15.lean) | proved | `03_multiple_schur_series.tex:250–252` | For all nonempty labelled skew diagrams and any commutative associative bilinear letter product, the two actual horizontal and vertical attachments partition the product's packed fillings by the weak or strict inequality between the ranks of the touching cells. |
| [Proposition 2.17](../Verification/Chapter02/2.17.lean) | partial | `03_multiple_schur_series.tex:273–282` | Cutting after a chosen block and concatenating two decompositions gives the manuscript's coefficient identity for commutative monoid letters. |
| [Theorem 2.19](../Verification/Chapter02/2.19.lean) | partial | `03_multiple_schur_series.tex:303–309` | The first-isomorphism step identifies the quotient module by the actual kernel of the free-diagram linearization with the full word module. |
| [Theorem 2.21](../Verification/Chapter02/2.21.lean) | pending | `03_multiple_schur_series.tex:343–349` | — |
| [Corollary 2.24](../Verification/Chapter02/2.24.lean) | pending | `03_multiple_schur_series.tex:376–378` | — |
| [Lemma 2.29](../Verification/Chapter02/2.29.lean) | pending | `03_multiple_schur_series.tex:432–434` | — |
| [Proposition 2.30](../Verification/Chapter02/2.30.lean) | pending | `03_multiple_schur_series.tex:447–461` | — |
| [Lemma 2.31](../Verification/Chapter02/2.31.lean) | proved | `03_multiple_schur_series.tex:470–472` | The induction in the manuscript uses preservation of each input's word length, exclusion of an empty term and the one-letter part of the product of two letters. |
| [Theorem 2.32](../Verification/Chapter02/2.32.lean) | pending | `03_multiple_schur_series.tex:484–542` | — |
| [Proposition 2.39](../Verification/Chapter02/2.39.lean) | partial | `03_multiple_schur_series.tex:620–622` | The proof pairs fillings of two independent pieces, factors their cell weights, and obtains multiplication under the actual upper-right and lower-left placement. |
| [Lemma 2.40](../Verification/Chapter02/2.40.lean) | partial | `03_multiple_schur_series.tex:633–635` | The word-character proof treats empty words, inputs of length at least two and pairs of letters, then extends the result bilinearly. |
| [Remark 2.41](../Verification/Chapter02/2.41.lean) | pending | `03_multiple_schur_series.tex:637–643` | — |
| [Theorem 2.42](../Verification/Chapter02/2.42.lean) | partial | `03_multiple_schur_series.tex:654–660` | The combinatorial part of the proof matches fillings to chains of initial ideals, identifies their weights, and expands the cut convolution on individual diagrams. |
| [Proposition 2.43](../Verification/Chapter02/2.43.lean) | proved | `03_multiple_schur_series.tex:667–669` | Expanding each consecutive block into its single-site characters and reassociating the actual cut convolution proves the identity on every labelled skew diagram and on the quotient by the linearization kernel, including empty blocks. |
| [Theorem 2.45](../Verification/Chapter02/2.45.lean) | pending | `03_multiple_schur_series.tex:694–708` | — |
| [Corollary 2.48](../Verification/Chapter02/2.48.lean) | pending | `03_multiple_schur_series.tex:743–749` | — |
| [Corollary 2.49](../Verification/Chapter02/2.49.lean) | pending | `03_multiple_schur_series.tex:768–770` | — |
| [Theorem 2.51](../Verification/Chapter02/2.51.lean) | pending | `03_multiple_schur_series.tex:798–800` | — |
| [Proposition 2.57](../Verification/Chapter02/2.57.lean) | pending | `03_multiple_schur_series.tex:870–872` | — |
| [Proposition 2.58](../Verification/Chapter02/2.58.lean) | pending | `03_multiple_schur_series.tex:884–898` | — |
| [Proposition 2.59](../Verification/Chapter02/2.59.lean) | pending | `03_multiple_schur_series.tex:914–916` | — |
| [Theorem 2.64](../Verification/Chapter02/2.64.lean) | pending | `03_multiple_schur_series.tex:1038–1040` | — |
| [Corollary 2.66](../Verification/Chapter02/2.66.lean) | pending | `03_multiple_schur_series.tex:1064–1066` | — |
| [Definition/proposition 2.68](../Verification/Chapter02/2.68.lean) | pending | `03_multiple_schur_series.tex:1084–1090` | — |
| [Proposition 2.69](../Verification/Chapter02/2.69.lean) | pending | `03_multiple_schur_series.tex:1102–1104` | — |
| [Proposition 2.70](../Verification/Chapter02/2.70.lean) | pending | `03_multiple_schur_series.tex:1113–1115` | — |
| [Theorem 2.71](../Verification/Chapter02/2.71.lean) | pending | `03_multiple_schur_series.tex:1145–1159` | — |
| [Corollary 2.74](../Verification/Chapter02/2.74.lean) | pending | `03_multiple_schur_series.tex:1194–1196` | — |
| [Theorem 2.75](../Verification/Chapter02/2.75.lean) | pending | `03_multiple_schur_series.tex:1215–1219` | — |
| [Theorem 2.78](../Verification/Chapter02/2.78.lean) | partial | `05_l_functions.tex:1354–1452` | The word-layer computation for the exceptional row with labels (3,4,5) is reproduced through its three terms. The printed sign argument does not establish the required sign for this row. |

## Chapter 3

| Item and verification file | Status | Manuscript proof | Checked scope |
|---|---|---|---|
| [Proposition 3.3](../Verification/Chapter03/3.3.lean) | partial | `04_schur_eisenstein_macmahon.tex:97–113` | The two specializations have the same rational image as formal Fourier series, and their generator identities use exact binomial divisor sums. |
| [Theorem 3.5](../Verification/Chapter03/3.5.lean) | partial | `04_schur_eisenstein_macmahon.tex:144–146` | The full skew determinant is defined from Newton’s recursion and specialized to formal Fourier series; its equality with the analytic multiple Eisenstein sum remains open in Lean. |
| [Lemma 3.7](../Verification/Chapter03/3.7.lean) | proved | `04_schur_eisenstein_macmahon.tex:166–172` | Newton’s identity gives the first exponential, the preceding column-expansion identity gives the second, and taking their formal logarithms identifies every power sum and hence the two specialization maps. |
| [Proposition 3.8](../Verification/Chapter03/3.8.lean) | pending | `04_schur_eisenstein_macmahon.tex:183–185` | — |
| [Theorem 3.12](../Verification/Chapter03/3.12.lean) | partial | `04_schur_eisenstein_macmahon.tex:297–344` | The inverse matrix and Bernoulli specialization follow the manuscript; the all-degree Fourier specialization is proved from its divisor formulas, while the logarithmic sine argument, subdiagram and grading statements remain pending. |
| [Corollary 3.14](../Verification/Chapter03/3.14.lean) | pending | `04_schur_eisenstein_macmahon.tex:382–384` | — |
| [Theorem 3.16](../Verification/Chapter03/3.16.lean) | pending | `04_schur_eisenstein_macmahon.tex:431–445` | — |
| [Lemma 3.17](../Verification/Chapter03/3.17.lean) | partial | `04_schur_eisenstein_macmahon.tex:460–480` | The complete homogeneous series prove tensor coassociativity, both counit laws and all of (ii), including reversed composition of formal diffeomorphisms, while the connected grading and Takeuchi antipode in (i) remain pending. |
| [Theorem 3.18](../Verification/Chapter03/3.18.lean) | partial | `04_schur_eisenstein_macmahon.tex:496–498` | Assuming the cited Bernoulli winding identity from 3.16 and the two antipode identities from 3.17(i), the written proof gives the Fourier convolution and identifies the inverse winding with winding by the character composed with the antipode. |
| [Lemma 3.21](../Verification/Chapter03/3.21.lean) | partial | `04_schur_eisenstein_macmahon.tex:550–575` | The alternant expansion and the invertible Vandermonde quotient prove vanishing outside the containing diagrams in every finite rank; the new diagonal and one-box coefficients after substitution are pending. |
| [Theorem 3.22](../Verification/Chapter03/3.22.lean) | pending | `04_schur_eisenstein_macmahon.tex:591–617` | — |
| [Corollary 3.23](../Verification/Chapter03/3.23.lean) | pending | `04_schur_eisenstein_macmahon.tex:627–629` | — |
| [Proposition 3.25](../Verification/Chapter03/3.25.lean) | pending | `04_schur_eisenstein_macmahon.tex:651–657` | — |
| [Theorem 3.29](../Verification/Chapter03/3.29.lean) | pending | `04_schur_eisenstein_macmahon.tex:703–709` | — |
| [Theorem 3.30](../Verification/Chapter03/3.30.lean) | pending | `04_schur_eisenstein_macmahon.tex:740–770` | — |
| [Theorem 3.31](../Verification/Chapter03/3.31.lean) | pending | `04_schur_eisenstein_macmahon.tex:784–786` | — |
| [Corollary 3.33](../Verification/Chapter03/3.33.lean) | pending | `04_schur_eisenstein_macmahon.tex:815–821` | — |
| [Theorem 3.35](../Verification/Chapter03/3.35.lean) | pending | `04_schur_eisenstein_macmahon.tex:871–883` | — |
| [Proposition 3.36](../Verification/Chapter03/3.36.lean) | partial | `04_schur_eisenstein_macmahon.tex:917–923` | Conjugating the partial derivative in the first power sum with the transition gives the stated factorial formula for the lowering operator on every power sum. |
| [Theorem 3.37](../Verification/Chapter03/3.37.lean) | pending | `04_schur_eisenstein_macmahon.tex:969–973` | — |
| [Theorem 3.39](../Verification/Chapter03/3.39.lean) | pending | `04_schur_eisenstein_macmahon.tex:1026–1091` | — |
| [Proposition 3.43](../Verification/Chapter03/3.43.lean) | partial | `04_schur_eisenstein_macmahon.tex:1165–1169` | Lean proves the saturation criterion for rationally spanning images of integral coefficient sequences in its representative formulation. |
| [Proposition 3.44](../Verification/Chapter03/3.44.lean) | partial | `04_schur_eisenstein_macmahon.tex:1185–1195` | Unitriangular elimination proves the integral power-sum coordinates and directness for every subring of the rationals; explicit binomial recurrence replaces the manuscript’s Möbius-inversion step. |

## Chapter 4

| Item and verification file | Status | Manuscript proof | Checked scope |
|---|---|---|---|
| [Theorem 4.2](../Verification/Chapter04/4.2.lean) | pending | `05_l_functions.tex:569–579` | — |
| [Theorem 4.3](../Verification/Chapter04/4.3.lean) | pending | `05_l_functions.tex:523–537` | — |
| [Corollary 4.4](../Verification/Chapter04/4.4.lean) | pending | `05_l_functions.tex:581–591` | — |
| [Theorem 4.7](../Verification/Chapter04/4.7.lean) | pending | `05_l_functions.tex:511–521` | — |
| [Lemma 4.10](../Verification/Chapter04/4.10.lean) | pending | `05_l_functions.tex:218–236` | — |
| [Lemma 4.11](../Verification/Chapter04/4.11.lean) | pending | `05_l_functions.tex:241–247` | — |
| [Lemma 4.12](../Verification/Chapter04/4.12.lean) | pending | `05_l_functions.tex:261–279` | — |
| [Lemma 4.14](../Verification/Chapter04/4.14.lean) | proved | `05_l_functions.tex:318–339` | Dominated convergence gives the prescribed jumps, the minimum of each pair of cuts gives the product and norm bound, and absolute rearrangement gives uniform closure and commutation with both actual limits. |
| [Lemma 4.15](../Verification/Chapter04/4.15.lean) | proved | `05_l_functions.tex:359–378` | Splitting the height into its three signs gives the boundary indicator, its unique jump, the norm bound two, and both actual one-sided limits. |
| [Lemma 4.16](../Verification/Chapter04/4.16.lean) | pending | `05_l_functions.tex:413–471` | — |
| [Proposition 4.17](../Verification/Chapter04/4.17.lean) | pending | `05_l_functions.tex:481–509` | — |
| [Lemma 4.19](../Verification/Chapter04/4.19.lean) | pending | `05_l_functions.tex:555–565` | — |
| [Proposition 4.22](../Verification/Chapter04/4.22.lean) | pending | `05_l_functions.tex:645–673` | — |
| [Lemma 4.23](../Verification/Chapter04/4.23.lean) | partial | `05_l_functions.tex:692–707` | The termwise Gamma integral identifies the Mellin transform with the Fourier Dirichlet series on an initial half-plane; the inverse vertical integral remains open here. |
| [Lemma 4.24](../Verification/Chapter04/4.24.lean) | partial | `05_l_functions.tex:712–718` | For each index with entries at least two, dominated convergence gives the multiple zeta limit of its ordered Fourier series; the phase and the finite linearity step give the cusp calibration once the cited triangular expansion (1.33) is supplied for the lattice MES. |
| [Theorem 4.26](../Verification/Chapter04/4.26.lean) | pending | `05_l_functions.tex:741–810` | — |
| [Theorem 4.29](../Verification/Chapter04/4.29.lean) | partial | `05_l_functions.tex:1127–1197` | For the depth-two even-weight case, the written proof cancels the even diagonal and exhibits the same four odd-row witnesses in the remaining parity and order cases. |
| [Theorem 4.31](../Verification/Chapter04/4.31.lean) | pending | `05_l_functions.tex:1035–1067` | — |
| [Lemma 4.33](../Verification/Chapter04/4.33.lean) | pending | `05_l_functions.tex:924–946` | — |
| [Lemma 4.34](../Verification/Chapter04/4.34.lean) | proved | `05_l_functions.tex:963–969` | For any integer K and Fourier coefficients of polynomial growth, subtracting the finite Laurent part gives a holomorphic continuation to Re(s)>−N. For 0≤n<N, L(−n) equals (−1)ⁿn! times the coefficient of tⁿ in that Laurent part, including zero for an absent power. |
| [Lemma 4.36](../Verification/Chapter04/4.36.lean) | pending | `05_l_functions.tex:999–1025` | — |
| [Lemma 4.38](../Verification/Chapter04/4.38.lean) | pending | `05_l_functions.tex:1099–1109` | — |
| [Theorem 4.40](../Verification/Chapter04/4.40.lean) | pending | `05_l_functions.tex:1205–1207`, `05_l_functions.tex:1222–1226` | — |
| [Proposition 4.43](../Verification/Chapter04/4.43.lean) | pending | `05_l_functions.tex:1275–1293` | — |
| [Lemma 4.45](../Verification/Chapter04/4.45.lean) | partial | `05_l_functions.tex:1327–1345` | The telescoping last-letter identity for the words in the tableau decomposition is proved at arbitrary depth. |
| [Corollary 4.46](../Verification/Chapter04/4.46.lean) | pending | `05_l_functions.tex:1350–1352` | — |

## Chapter 5

| Item and verification file | Status | Manuscript proof | Checked scope |
|---|---|---|---|
| [Theorem 5.1](../Verification/Chapter05/5.1.lean) | partial | `06_primes.tex:42–79` | The written polynomial calculation for both Schur expressions is verified, including the multiple of the stated relation, while identification with the weighted-partition Fourier series is pending. |
| [Theorem 5.5](../Verification/Chapter05/5.5.lean) | partial | `06_primes.tex:243–257` | The lower-density expression is defined using a liminf and its unconditional numerical constant exceeds 0.2139. The asserted asymptotic estimates remain outstanding. The pointwise integer inequality and its summed two-moment bound are proved for every multiplicity function; the analytic density estimates remain pending. |
| [Theorem 5.7](../Verification/Chapter05/5.7.lean) | partial | `06_primes.tex:427–458` | The exact number of index pairs, fixed-modulus equidistribution with an explicit constant and the uniform square-free bound are proved; the analytic tail estimates and passage to the limit are pending. |
| [Lemma 5.8](../Verification/Chapter05/5.8.lean) | proved | `06_primes.tex:310–316` | Writing j = r + ts gives exactly gcd(n,t) lifts of each compatible residue in the interval of length nt, and the induction counts these lifts and divides by the number of joint periods to obtain the result for every signed interval and coefficient. |
| [Lemma 5.10](../Verification/Chapter05/5.10.lean) | proved | `06_primes.tex:343–345` | For every cutoff and odd modulus the absolute error in the count of admissible prime-pair gaps is at most the cutoff times the joint period. |
| [Lemma 5.11](../Verification/Chapter05/5.11.lean) | proved | `06_primes.tex:356–358` | The uniform congruence bound holds for all odd square-free moduli, including modulus one, with the original nonempty-set indicator and a stronger integer floor bound. |
| [Lemma 5.13](../Verification/Chapter05/5.13.lean) | proved | `06_primes.tex:382–393` | With the cited classical Romanov lemma as input, the divisor identity, the order comparison and the convergent Euler product for b(m)/m give summability of the stated series over all odd square-free integers. |
| [Lemma 5.14](../Verification/Chapter05/5.14.lean) | pending | `06_primes.tex:405–425` | — |
