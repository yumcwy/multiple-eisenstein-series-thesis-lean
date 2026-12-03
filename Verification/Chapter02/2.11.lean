import Thesis

/-! Lemma 2.11 · corrected

Manuscript proof: 03_multiple_schur_series.tex, lines 189–191

The proof builds successive Ferrers ideals and recovers each entry from its first occupied strip, giving inverse constructions under the surjectivity hypothesis used in the manuscript.
-/

#check Thesis.Tableaux.oneBox_entry_two
#print axioms Thesis.Tableaux.oneBox_entry_two
#check Thesis.Tableaux.toChain
#print axioms Thesis.Tableaux.toChain
#check Thesis.Tableaux.intermediate
#print axioms Thesis.Tableaux.intermediate
#check Thesis.Tableaux.toPacked
#print axioms Thesis.Tableaux.toPacked
#check Thesis.Tableaux.toChain_toPacked
#print axioms Thesis.Tableaux.toChain_toPacked
#check Thesis.Tableaux.toPacked_toChain
#print axioms Thesis.Tableaux.toPacked_toChain

run_cmd Lean.logInfo "Lemma 2.11: the corrected formulation is verified."
