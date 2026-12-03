import Thesis

/-! Lemma 4.34 · proved

Manuscript proof: 05_l_functions.tex, lines 963–969

For any integer K and Fourier coefficients of polynomial growth, subtracting the finite Laurent part gives a holomorphic continuation to Re(s)>−N. For 0≤n<N, L(−n) equals (−1)ⁿn! times the coefficient of tⁿ in that Laurent part, including zero for an absent power.
-/

#check Thesis.Analytic.fourier_mellin_subtraction_int
#print axioms Thesis.Analytic.fourier_mellin_subtraction_int
#check Thesis.Analytic.fourier_mellin_subtraction
#print axioms Thesis.Analytic.fourier_mellin_subtraction
#check Thesis.Analytic.mellin_subtraction
#print axioms Thesis.Analytic.mellin_subtraction
#check Thesis.Analytic.normalizedMellin_eq
#print axioms Thesis.Analytic.normalizedMellin_eq
#check Thesis.Analytic.normalizedMellin_differentiableAt
#print axioms Thesis.Analytic.normalizedMellin_differentiableAt
#check Thesis.Analytic.normalizedMellin_neg_nat
#print axioms Thesis.Analytic.normalizedMellin_neg_nat
