import Thesis

/-! Theorem 3.12 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 297–344

The inverse matrix and Bernoulli specialization follow the manuscript; the all-degree Fourier specialization is proved from its divisor formulas, while the logarithmic sine argument, subdiagram and grading statements remain pending.
-/

#check Thesis.Schur.Transition.theta
#print axioms Thesis.Schur.Transition.theta
#check Thesis.Schur.Transition.theta_X_explicit
#print axioms Thesis.Schur.Transition.theta_X_explicit
#check Thesis.Schur.Transition.theta_symm_X_explicit
#print axioms Thesis.Schur.Transition.theta_symm_X_explicit
#check Thesis.Schur.Transition.specialization
#print axioms Thesis.Schur.Transition.specialization
#check Thesis.Schur.Transition.skew_transition
#print axioms Thesis.Schur.Transition.skew_transition
#check Thesis.Schur.Transition.constant_specialization
#print axioms Thesis.Schur.Transition.constant_specialization
#check Thesis.Schur.Transition.firstKind_spec
#print axioms Thesis.Schur.Transition.firstKind_spec
#check Thesis.Schur.Transition.secondKind_spec
#print axioms Thesis.Schur.Transition.secondKind_spec
#check Thesis.Schur.firstRow_expansion
#print axioms Thesis.Schur.firstRow_expansion
#check Thesis.Schur.secondRow_expansion
#print axioms Thesis.Schur.secondRow_expansion
#check Thesis.Schur.central_vanishes
#print axioms Thesis.Schur.central_vanishes
#check Thesis.Schur.firstRow_three
#print axioms Thesis.Schur.firstRow_three
#check Thesis.Schur.secondRow_four
#print axioms Thesis.Schur.secondRow_four

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 3.12 is partial. See docs/verification.md for the proved components."
