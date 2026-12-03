import Thesis

/-! Lemma 5.10 · proved

Manuscript proof: 06_primes.tex, lines 343–345

For every cutoff and odd modulus the absolute error in the count of admissible prime-pair gaps is at most the cutoff times the joint period.
-/

#check Thesis.Primes.Periods.equidistribution
#print axioms Thesis.Primes.Periods.equidistribution
#check Thesis.Primes.Periods.equidistribution_scaled
#print axioms Thesis.Primes.Periods.equidistribution_scaled
#check Thesis.Primes.Periods.prefix_error
#print axioms Thesis.Primes.Periods.prefix_error
#check Thesis.Primes.Periods.pairCount
#print axioms Thesis.Primes.Periods.pairCount
#check Thesis.Primes.Periods.pairCard_eq
#print axioms Thesis.Primes.Periods.pairCard_eq
