import Thesis

/-! Theorem 2.42 · partial

Manuscript proof: 03_multiple_schur_series.tex, lines 654–660

The combinatorial part of the proof matches fillings to chains of initial ideals, identifies their weights, and expands the cut convolution on individual diagrams.
-/

#check Thesis.Tableaux.toChain_toPacked
#print axioms Thesis.Tableaux.toChain_toPacked
#check Thesis.Tableaux.toPacked_toChain
#print axioms Thesis.Tableaux.toPacked_toChain
#check Thesis.Tableaux.standardization
#print axioms Thesis.Tableaux.standardization
#check Thesis.Tableaux.splittingEquiv
#print axioms Thesis.Tableaux.splittingEquiv
#check Thesis.Tableaux.term_glue
#print axioms Thesis.Tableaux.term_glue
#check Thesis.Tableaux.series_cut
#print axioms Thesis.Tableaux.series_cut
#check Thesis.Tableaux.intervals_convolution
#print axioms Thesis.Tableaux.intervals_convolution

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 2.42 is partial. See docs/verification.md for the proved components."
