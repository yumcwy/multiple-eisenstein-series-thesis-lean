import Thesis

/-! Lemma 1.40 · proved

Manuscript proof: 02_background.tex, lines 618–618

The cited proof differentiates both the cotangent partial-fraction expansion and its Fourier expansion k−1 times, yielding the stated positive-index normalization.
-/

#check iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow
#print axioms iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow
#check pi_mul_cot_pi_q_exp
#print axioms pi_mul_cot_pi_q_exp
#check EisensteinSeries.qExpansion_identity_pnat
#print axioms EisensteinSeries.qExpansion_identity_pnat
