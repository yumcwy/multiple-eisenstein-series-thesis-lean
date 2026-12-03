import Thesis

/-! Proposition 1.46 · proved

Manuscript proof: 02_background.tex, lines 723–728

Logarithmic differentiation of the eta product gives the discriminant derivative; collecting the Lambert-series terms by their product gives the divisor sum. The general slash formula has coefficient 6/(πi).
-/

#check ModularForm.discriminant_eq_q_prod
#print axioms ModularForm.discriminant_eq_q_prod
#check ModularForm.tsum_logDeriv_eta_q
#print axioms ModularForm.tsum_logDeriv_eta_q
#check Thesis.ClassicalModular.lambert_sigma
#print axioms Thesis.ClassicalModular.lambert_sigma
#check EisensteinSeries.E2_eq_tsum_cexp
#print axioms EisensteinSeries.E2_eq_tsum_cexp
#check ModularForm.logDeriv_eta_eq_E2
#print axioms ModularForm.logDeriv_eta_eq_E2
#check ModularForm.normalizedDerivOfComplex_discriminant
#print axioms ModularForm.normalizedDerivOfComplex_discriminant
#check Thesis.ClassicalModular.E2_slash
#print axioms Thesis.ClassicalModular.E2_slash
