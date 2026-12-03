import Thesis

/-! Lemma 4.14 · proved

Manuscript proof: 05_l_functions.tex, lines 318–339

Dominated convergence gives the prescribed jumps, the minimum of each pair of cuts gives the product and norm bound, and absolute rearrangement gives uniform closure and commutation with both actual limits.
-/

#check Thesis.Analytic.jumpTail_hasJumps
#print axioms Thesis.Analytic.jumpTail_hasJumps
#check Thesis.Analytic.HasJumps.norm_eq
#print axioms Thesis.Analytic.HasJumps.norm_eq
#check Thesis.Analytic.jumpFunctions_add
#print axioms Thesis.Analytic.jumpFunctions_add
#check Thesis.Analytic.jumpFunctions_mul
#print axioms Thesis.Analytic.jumpFunctions_mul
#check Thesis.Analytic.jumpFunctions_tsum
#print axioms Thesis.Analytic.jumpFunctions_tsum
