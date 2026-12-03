import Thesis

/-! Theorem 3.5 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 144–146

The full skew determinant is defined from Newton’s recursion and specialized to formal Fourier series; its equality with the analytic multiple Eisenstein sum remains open in Lean.
-/

#check Thesis.Schur.Transition.elementaryAt
#print axioms Thesis.Schur.Transition.elementaryAt
#check Thesis.Schur.Transition.skewSchur
#print axioms Thesis.Schur.Transition.skewSchur
#check Thesis.Schur.Transition.skew_transition
#print axioms Thesis.Schur.Transition.skew_transition

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 3.5 is partial. See docs/verification.md for the proved components."
