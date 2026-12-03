import Thesis

/-! Theorem 2.78 · partial

Manuscript proof: 05_l_functions.tex, lines 1354–1452

The word-layer computation for the exceptional row with labels (3,4,5) is reproduced through its three terms. The printed sign argument does not establish the required sign for this row.
-/

#check Thesis.Analytic.exceptionalRowCoefficients
#print axioms Thesis.Analytic.exceptionalRowCoefficients

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 2.78 is partial. See docs/verification.md for the proved components."
