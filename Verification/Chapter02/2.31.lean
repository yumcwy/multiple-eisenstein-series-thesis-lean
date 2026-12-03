import Thesis

/-! Lemma 2.31 · proved

Manuscript proof: 03_multiple_schur_series.tex, lines 470–472

The induction in the manuscript uses preservation of each input's word length, exclusion of an empty term and the one-letter part of the product of two letters.
-/

#check Thesis.Tableaux.Words.length_bound
#print axioms Thesis.Tableaux.Words.length_bound
#check Thesis.Tableaux.Words.oneLetterPart
#print axioms Thesis.Tableaux.Words.oneLetterPart
#check Thesis.Tableaux.Words.letterProduct
#print axioms Thesis.Tableaux.Words.letterProduct
#check Thesis.Tableaux.Words.full_merge
#print axioms Thesis.Tableaux.Words.full_merge
