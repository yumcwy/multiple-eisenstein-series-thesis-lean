import Thesis

/-! Lemma 3.7 · proved

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 166–172

Newton’s identity gives the first exponential, the preceding column-expansion identity gives the second, and taking their formal logarithms identifies every power sum and hence the two specialization maps.
-/

#check Thesis.Schur.Columns.eisenstein_columns_of_expansion
#print axioms Thesis.Schur.Columns.eisenstein_columns_of_expansion
#check Thesis.Schur.Columns.eisenstein_columns
#print axioms Thesis.Schur.Columns.eisenstein_columns
#check Thesis.Schur.Columns.column_specialization
#print axioms Thesis.Schur.Columns.column_specialization
#check Thesis.Schur.Columns.newton_specialization
#print axioms Thesis.Schur.Columns.newton_specialization
