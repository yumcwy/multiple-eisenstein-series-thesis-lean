import Thesis

/-! Proposition 2.43 · proved

Manuscript proof: 03_multiple_schur_series.tex, lines 667–669

Expanding each consecutive block into its single-site characters and reassociating the actual cut convolution proves the identity on every labelled skew diagram and on the quotient by the linearization kernel, including empty blocks.
-/

#check Thesis.Tableaux.Intervals.cutsBetween
#print axioms Thesis.Tableaux.Intervals.cutsBetween
#check Thesis.Tableaux.Intervals.matrix_cut
#print axioms Thesis.Tableaux.Intervals.matrix_cut
#check Thesis.Tableaux.Intervals.single_site_expansion
#print axioms Thesis.Tableaux.Intervals.single_site_expansion
#check Thesis.Tableaux.Intervals.consecutive_convolution
#print axioms Thesis.Tableaux.Intervals.consecutive_convolution
#check Thesis.Tableaux.Intervals.consecutive_schur_series
#print axioms Thesis.Tableaux.Intervals.consecutive_schur_series
#check Thesis.Tableaux.Intervals.quotient_consecutive_convolution
#print axioms Thesis.Tableaux.Intervals.quotient_consecutive_convolution
