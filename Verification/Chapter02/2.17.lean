import Thesis

/-! Proposition 2.17 · partial

Manuscript proof: 03_multiple_schur_series.tex, lines 273–282

Cutting after a chosen block and concatenating two decompositions gives the manuscript's coefficient identity for commutative monoid letters.
-/

#check Thesis.Tableaux.splittingEquiv
#print axioms Thesis.Tableaux.splittingEquiv
#check Thesis.Tableaux.linearization_deconcatenation
#print axioms Thesis.Tableaux.linearization_deconcatenation

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 2.17 is partial. See docs/verification.md for the proved components."
