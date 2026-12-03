import Thesis

/-! Lemma 4.23 · partial

Manuscript proof: 05_l_functions.tex, lines 692–707

The termwise Gamma integral identifies the Mellin transform with the Fourier Dirichlet series on an initial half-plane; the inverse vertical integral remains open here.
-/

#check hasSum_mellin
#print axioms hasSum_mellin
#check Thesis.Analytic.mellin_expFourier
#print axioms Thesis.Analytic.mellin_expFourier

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Lemma 4.23 is partial. See docs/verification.md for the proved components."
