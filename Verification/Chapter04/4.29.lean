import Thesis

/-! Theorem 4.29 · partial

Manuscript proof: 05_l_functions.tex, lines 1127–1197

For the depth-two even-weight case, the written proof cancels the even diagonal and exhibits the same four odd-row witnesses in the remaining parity and order cases.
-/

#check Thesis.Analytic.doubleCoefficient_diagonal
#print axioms Thesis.Analytic.doubleCoefficient_diagonal
#check Thesis.Analytic.singleIndexOddRows
#print axioms Thesis.Analytic.singleIndexOddRows

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 4.29 is partial. See docs/verification.md for the proved components."
