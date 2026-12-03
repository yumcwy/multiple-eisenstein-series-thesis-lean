import Thesis

/-! Proposition 2.14 · partial

Manuscript proof: 03_multiple_schur_series.tex, lines 223–235

The surjectivity part follows the manuscript by lifting every basis word to its column, whose unique packed filling reads its letters in order.
-/

#check Thesis.Tableaux.strict_column
#print axioms Thesis.Tableaux.strict_column
#check Thesis.Tableaux.column_alphabet_size
#print axioms Thesis.Tableaux.column_alphabet_size
#check Thesis.Tableaux.linearization_column
#print axioms Thesis.Tableaux.linearization_column
#check Thesis.Tableaux.linearization_surjective
#print axioms Thesis.Tableaux.linearization_surjective

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 2.14 is partial. See docs/verification.md for the proved components."
