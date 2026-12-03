import Thesis

/-! Corollary 1.58 · proved

Manuscript proof: 02_background.tex, lines 844–850

The proof first writes the modular form as a polynomial in E₄ and E₆ and bounds the Cauchy-product coefficients, then uses the completed function and reciprocal Gamma to recover the meromorphic ordinary L-function and all its stated values.
-/

#check Thesis.Analytic.coefficientGrowth_of_levelOne_ring
#print axioms Thesis.Analytic.coefficientGrowth_of_levelOne_ring
#check Thesis.Analytic.levelOne_L_eq_tsum
#print axioms Thesis.Analytic.levelOne_L_eq_tsum
#check Thesis.Analytic.levelOne_L_special_with_growth
#print axioms Thesis.Analytic.levelOne_L_special_with_growth
