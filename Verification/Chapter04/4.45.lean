import Thesis

/-! Lemma 4.45 · partial

Manuscript proof: 05_l_functions.tex, lines 1327–1345

The telescoping last-letter identity for the words in the tableau decomposition is proved at arbitrary depth.
-/

#check Thesis.Analytic.odd_min_layer
#print axioms Thesis.Analytic.odd_min_layer

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Lemma 4.45 is partial. See docs/verification.md for the proved components."
