import Thesis

/-! Proposition 3.3 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 97–113

The two specializations have the same rational image as formal Fourier series, and their generator identities use exact binomial divisor sums.
-/

#check Thesis.Schur.Transition.forward_macmahonPower
#print axioms Thesis.Schur.Transition.forward_macmahonPower
#check Thesis.Schur.Transition.specialization
#print axioms Thesis.Schur.Transition.specialization
#check Thesis.Schur.Transition.theta
#print axioms Thesis.Schur.Transition.theta
#check Thesis.Schur.DepthOne.binomial_step
#print axioms Thesis.Schur.DepthOne.binomial_step
#check Thesis.Schur.DepthOne.evaluate_powerSum
#print axioms Thesis.Schur.DepthOne.evaluate_powerSum

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 3.3 is partial. See docs/verification.md for the proved components."
