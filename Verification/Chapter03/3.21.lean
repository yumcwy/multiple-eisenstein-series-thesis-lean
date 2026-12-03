import Thesis

/-! Lemma 3.21 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 550–575

The alternant expansion and the invertible Vandermonde quotient prove vanishing outside the containing diagrams in every finite rank; the new diagonal and one-box coefficients after substitution are pending.
-/

#check Thesis.Schur.Support.substitution_support
#print axioms Thesis.Schur.Support.substitution_support
#check Thesis.Schur.Support.bialternant
#print axioms Thesis.Schur.Support.bialternant
#check Thesis.Schur.Support.alternant_support
#print axioms Thesis.Schur.Support.alternant_support
#check Thesis.Schur.Support.permutation_overflow
#print axioms Thesis.Schur.Support.permutation_overflow
#check Thesis.Schur.Support.variable_difference
#print axioms Thesis.Schur.Support.variable_difference
#check Thesis.Schur.Support.schurCoefficient_basis
#print axioms Thesis.Schur.Support.schurCoefficient_basis

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Lemma 3.21 is partial. See docs/verification.md for the proved components."
