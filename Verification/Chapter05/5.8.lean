import Thesis

/-! Lemma 5.8 · proved

Manuscript proof: 06_primes.tex, lines 310–316

Writing j = r + ts gives exactly gcd(n,t) lifts of each compatible residue in the interval of length nt, and the induction counts these lifts and divides by the number of joint periods to obtain the result for every signed interval and coefficient.
-/

#check Thesis.Primes.Periods.periodic_count_int
#print axioms Thesis.Primes.Periods.periodic_count_int
#check Thesis.Primes.Periods.signedSolution
#print axioms Thesis.Primes.Periods.signedSolution
#check Thesis.Primes.Periods.period
#print axioms Thesis.Primes.Periods.period
#check Thesis.Primes.Periods.linear_lifts
#print axioms Thesis.Primes.Periods.linear_lifts
#check Thesis.Primes.Periods.interval_fiber
#print axioms Thesis.Primes.Periods.interval_fiber
#check Thesis.Primes.Periods.interval_count_by_lifting
#print axioms Thesis.Primes.Periods.interval_count_by_lifting
#check Thesis.Primes.Periods.count_full_periods
#print axioms Thesis.Primes.Periods.count_full_periods
#check Thesis.Primes.Periods.periodic_count
#print axioms Thesis.Primes.Periods.periodic_count
