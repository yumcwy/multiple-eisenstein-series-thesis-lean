import Thesis

/-! Theorem 2.19 · partial

Manuscript proof: 03_multiple_schur_series.tex, lines 303–309

The first-isomorphism step identifies the quotient module by the actual kernel of the free-diagram linearization with the full word module.
-/

#check Thesis.Tableaux.linearization_surjective
#print axioms Thesis.Tableaux.linearization_surjective
#check Thesis.Tableaux.linearizedWords
#print axioms Thesis.Tableaux.linearizedWords

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 2.19 is partial. See docs/verification.md for the proved components."
