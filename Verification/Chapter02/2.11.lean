import Thesis

/-! Lemma 2.11 · proved

Manuscript proof: 03_multiple_schur_series.tex, lines 189–191

A filling determines its ordered blocks of equal entries. Numbering the blocks gives the rank filling. Assigning the distinct entries in increasing order recovers the original filling. The correspondence holds over any linearly ordered alphabet.
-/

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
#check Thesis.Tableaux.fillingEquivDecomposition
#print axioms Thesis.Tableaux.fillingEquivDecomposition
#check Thesis.Tableaux.fillingEquivDecomposition_entry
#print axioms Thesis.Tableaux.fillingEquivDecomposition_entry
