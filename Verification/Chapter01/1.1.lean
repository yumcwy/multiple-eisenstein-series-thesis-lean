import Thesis

/-! Definition 1.1 · proved

Manuscript proof: 02_background.tex, lines 24–24

For both strict and weak MZVs, fix the largest variable and bound the inner sum by a power of the harmonic sum. If the last exponent is one, a positive fixed inner summand bounds the series below by a harmonic tail. The empty index has value one.
-/

#check Thesis.MultipleZeta.truncRev_le_harmonic
#print axioms Thesis.MultipleZeta.truncRev_le_harmonic
#check Thesis.MultipleZeta.star_le_harmonic
#print axioms Thesis.MultipleZeta.star_le_harmonic
#check Thesis.MultipleZeta.empty_values
#print axioms Thesis.MultipleZeta.empty_values
#check Thesis.MultipleZeta.summable_last_iff
#print axioms Thesis.MultipleZeta.summable_last_iff
