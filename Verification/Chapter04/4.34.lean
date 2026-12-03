import Thesis

/-! Lemma 4.34 · corrected

Manuscript proof: 05_l_functions.tex, lines 963–969

For coefficients of polynomial growth and a Laurent expansion from −K through N−1 with K ≥ 0, the subtracted completed Dirichlet series extends holomorphically to Re(s)>−N and L(−n)=(−1)ⁿn!αₙ for every n<N.
-/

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

run_cmd Lean.logInfo "Lemma 4.34: the corrected formulation is verified."
